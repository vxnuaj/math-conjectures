/- A shifted unweighted count and the missing support link in the tied case. -/
import Msverify.K3.Q2.Endpoint
import Msverify.EstablishedBounds.Grid
import Msverify.K3.Live.Direct

namespace Msverify.K3.Independent.Suffix

open Q2.JointFractional Q2.Endpoint Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2))

noncomputable def shift (a : A) : ℝ :=
  (X.aggregate a + (I.d2 - I.d3) * (P.flow a : ℝ)) / I.d2

abbrev Count := C1.Grid.Box tail head (shift X P) (allBalance I.source I.terminal)

theorem nonneg (a : A) : 0 ≤ shift X P a :=
  div_nonneg (add_nonneg ((X.isFractional tail head).1 a)
    (mul_nonneg (sub_nonneg.mpr I.d3_le_d2)
      (by exact_mod_cast P.flow_nonneg a))) I.d2_pos.le

theorem balance (he : I.d1 = I.d2) (v : V) :
    div tail head (shift X P) v = (allBalance I.source I.terminal v : ℝ) := by
  have hs : div tail head (shift X P) v =
      (div tail head X.aggregate v + (I.d2-I.d3) *
        div tail head (fun a => (P.flow a : ℝ)) v) / I.d2 := by
    simp only [div,shift,← sum_div,sum_add_distrib,← mul_sum]
    ring
  rw [hs, (X.isFractional tail head).2, P.real_div_flow, div_eq_iff I.d2_pos.ne']
  rw [multiflowBalance, Fin.sum_univ_three]
  change realEndpointBalance _ _ I.d1 _ + realEndpointBalance _ _ I.d2 _ +
    realEndpointBalance _ _ I.d3 _ + _ = _
  rw [he]
  simp only [allBalance,endpointBalance,realEndpointBalance,Int.cast_add,Int.cast_sub,
    Int.cast_ite,Int.cast_one,Int.cast_zero]
  split_ifs <;> ring

theorem mixture (he : I.d1 = I.d2) :
    ∃ p : FiniteProbability (Count X P), ∀ a,
      p.expectation (fun g => (g.value a : ℝ)) = shift X P a :=
  floorCeilFlow_convex_decomposition tail head (nonneg X P) (balance X P he)
    (by simp [allBalance,sum_add_distrib,sum_endpointBalance])

variable {X P}
theorem nn (g : Count X P) (a : A) : 0 ≤ g.value a :=
  (Int.floor_nonneg.mpr (nonneg X P a)).trans (g.lower_le a)

theorem large (g : Count X P) (e : A) (hp : P.flow e = 1)
    (he : I.d2 + I.d3 < X.aggregate e) : 2 ≤ g.value e := by
  apply le_trans _ (g.lower_le e)
  rw [Int.le_floor,shift,hp,le_div_iff₀ I.d2_pos]
  push_cast
  linarith

theorem small (g : Count X P) (a : A) :
    (X.aggregate a ≤ I.d3 → g.value a ≤ 1) ∧
    (X.aggregate a ≤ I.d2 + I.d3 → g.value a ≤ 2) ∧
    (P.flow a = 0 → X.aggregate a ≤ I.d2 → g.value a ≤ 1) := by
  have h := I.d3_le_d2
  refine ⟨fun _ => (g.le_upper a).trans ?_,fun _ => (g.le_upper a).trans ?_,
    fun _ _ => (g.le_upper a).trans ?_⟩ <;>
    rw [Int.ceil_le,shift,div_le_iff₀ I.d2_pos] <;>
    rcases P.flow_eq_zero_or_one a with hq|hq <;> rw [hq] <;> push_cast <;> linarith

theorem lower (g : Count X P) (a : A) :
    X.aggregate a < (g.value a : ℝ) * I.d2 + I.d2 := by
  have h := Int.floor_le_iff.mp (g.lower_le a)
  rw [shift,div_lt_iff₀ I.d2_pos] at h
  linarith [mul_nonneg (sub_nonneg.mpr I.d3_le_d2)
    (show (0:ℝ) ≤ P.flow a by exact_mod_cast P.flow_nonneg a)]

variable (X P)

/-- Only arcs where the shifted mean is below one can have gaps. -/
noncomputable def gaps (S : Finset A) : Finset A :=
  S.filter fun a => P.flow a = 1 ∧ X.aggregate a < I.d3

noncomputable def loss (S : Finset A) : ℝ :=
  ∑ a ∈ gaps X P S, (I.d3 - X.aggregate a)

theorem cover (he : I.d1 = I.d2) (S : Finset A) (hS : loss X P S < I.d2) :
    ∃ g : Count X P, ∀ a ∈ S, P.flow a ≤ g.value a := by
  obtain ⟨p, hp⟩ := mixture X P he
  let B := gaps X P S
  let lost (g : Count X P) := ∑ a ∈ B, (1 - (g.value a : ℝ))
  have avg : p.expectation lost = loss X P S / I.d2 := by
    unfold FiniteProbability.expectation lost
    simp_rw [mul_sum]
    rw [sum_comm]
    unfold loss
    rw [sum_div]
    apply sum_congr rfl
    intro a ha
    have h := (mem_filter.mp ha).2.1
    simp only [mul_sub,mul_one,sum_sub_distrib,p.sum_weight]
    change 1 - p.expectation (fun g => (g.value a : ℝ)) = _
    rw [hp,shift,h,Int.cast_one]
    field_simp [I.d2_pos.ne']
    ring
  obtain ⟨g, hg⟩ := (C1.Grid.bracket _ _ _ avg).1
  have ht : lost g < 1 := hg.trans_lt ((div_lt_iff₀ I.d2_pos).mpr (by simpa using hS))
  refine ⟨g, fun a ha => ?_⟩
  rcases P.flow_eq_zero_or_one a with hzero|hone
  · rw [hzero]
    exact nn g a
  rw [hone]
  by_cases h : X.aggregate a < I.d3
  · have haB : a ∈ B := mem_filter.mpr ⟨ha,hone,h⟩
    have hs : 1 - (g.value a : ℝ) ≤ lost g := by
      apply single_le_sum _ haB
      intro b hb
      exact sub_nonneg.mpr (by exact_mod_cast (small g b).1 (mem_filter.mp hb).2.2.le)
    have hn : (0 : ℝ) < g.value a := by linarith
    have hn' : (0 : ℤ) < g.value a := by exact_mod_cast hn
    omega
  · apply le_trans _ (g.lower_le a)
    rw [Int.le_floor,shift,hone,le_div_iff₀ I.d2_pos]
    push_cast
    linarith

theorem one_edge (he : I.d1 = I.d2) (e f : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e) (hf : P.flow f = 1) (hpos : 0 < X.aggregate f) :
    ∃ g : Count X P, 2 ≤ g.value e ∧ 1 ≤ g.value f := by
  obtain ⟨g,hg⟩ := cover X P he {f} (by
    rw [loss,gaps,filter_singleton]
    split <;> simp <;> linarith [I.d3_le_d2, I.d2_pos])
  exact ⟨g,large g e hp hbig,by simpa [hf] using hg f (mem_singleton_self _)⟩


variable {X P}

def Uses (e : A) (q : Routing tail head I.source I.terminal) : Prop :=
  (q 2).flow e = 1 ∧ ((q 0).flow e = 1 ∨ (q 1).flow e = 1)

theorem label (he : I.d1 = I.d2) (g : Count X P)
    (R : DirectedPath tail head I.source (I.terminal 2))
    (hr : ∀ a, R.flow a ≤ g.value a)
    (ha : ∀ a, X.aggregate a < I.d2 → g.value a ≤ 1 + R.flow a)
    (hb : ∀ a, R.flow a = 1 → I.d2 + I.d3 < X.aggregate a → 2 ≤ g.value a)
    (e : A) (hre : R.flow e = 1) (hbig : I.d2 + I.d3 < X.aggregate e) :
    ∃ q : Routing tail head I.source I.terminal, q 2 = R ∧ pathLoad q = g.value ∧
      FinalGood tail head X q ∧ Uses (I := I) e q := by
  obtain ⟨q, hq, hn⟩ := extend_third I.dag I.terminal_ne_source g.div_value R hr
  subst R
  refine ⟨q, rfl, hn, ?_, hre, ?_⟩
  · intro a
    have h := lower g a
    have hu := small g a
    have ht := Direct.total_bound X a
    have hx := (X.isFractional tail head).1 a
    specialize ha a
    specialize hb a
    rw [← hn,pathLoad] at h hu ha hb
    rw [abs_le,routingLoad,Fin.sum_univ_three]
    change -I.d1 ≤ I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
        I.d3 * ((q 2).flow a : ℝ) - _ ∧
      I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
        I.d3 * ((q 2).flow a : ℝ) - _ ≤ _
    have hd := I.d3_le_d2
    have hd' := I.d3_pos
    rcases (q 0).flow_eq_zero_or_one a with h0|h0 <;>
      rcases (q 1).flow_eq_zero_or_one a with h1|h1 <;>
      rcases (q 2).flow_eq_zero_or_one a with h2|h2 <;>
      norm_num [h0,h1,h2] at h hu ha hb ⊢ <;> grind
  · have hg := hb e hre hbig
    rw [← hn,pathLoad] at hg
    have := (q 0).flow_eq_zero_or_one e
    have := (q 1).flow_eq_zero_or_one e
    omega

theorem prescribed (he : I.d1 = I.d2) (e : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e) (h : loss X P univ < I.d2) :
    ∃ q : Routing tail head I.source I.terminal, q 2 = P ∧
      FinalGood tail head X q ∧ Uses (I := I) e q := by
  obtain ⟨g,hg⟩ := cover X P he univ h
  obtain ⟨q,hq,_,hgood,hu⟩ := label he g P (fun a => hg a (mem_univ _)) (by
    intro a hl
    rcases P.flow_eq_zero_or_one a with h0|h1
    · simpa [h0] using (small g a).2.2 h0 hl.le
    · rw [h1]
      exact (small g a).2.1 (by linarith [I.d3_pos]))
    (large g) e hp hbig
  exact ⟨q,hq,hgood,hu⟩


/-- Every third path in the original graph avoids other arcs above D+b. -/
def OnlyHigh (X : K3FractionalFlow tail head I) (e : A) : Prop :=
  ∀ R : DirectedPath tail head I.source (I.terminal 2), ∀ a, R.flow a = 1 →
    I.d2 + I.d3 < X.aggregate a → a = e

def mark (g : Count X P) (e a : A) : Prop :=
  X.aggregate a < I.d2 ∨ (a = e ∧ g.value e = 2)

theorem carrier (g : Count X P) (e : A) :
    Carrier tail head I.source I.terminal (mark g e) g.value := by
  refine ⟨I.dag,I.terminal_ne_source,nn g,?_,g.div_value⟩
  intro a h
  rcases h with h|⟨rfl,h⟩
  · exact (small g a).2.1 (by linarith [I.d3_pos])
  · exact h.le

def Linked (g : Count X P) (e : A) : Prop :=
  ∀ a, Last tail head g.value (Doubled (mark g e) g.value) a →
    Reach tail head g.value (head a) (I.terminal 2)

theorem endpoint (g : Count X P) (e : A) :
    Linked g e ↔ Labelable tail head I.source I.terminal (mark g e) g.value := by
  have c := carrier g e
  constructor
  · intro h
    by_cases hex : ∃ a, Doubled (mark g e) g.value a
    · obtain ⟨a,ha,_⟩ := c.last_doubled hex
      exact (c.labelable_iff_last ha).mpr (h a ha)
    · exact c.labelable_of_empty hex
  · intro h a ha
    exact (c.labelable_iff_last ha).mp h

theorem marked_on_path (g : Count X P) (e a : A) (hp : P.flow e = 1)
    (ha : Doubled (mark g e) g.value a) : P.flow a = 1 := by
  rcases ha with ⟨h|⟨rfl,_⟩,h2⟩
  · rcases P.flow_eq_zero_or_one a with h0|h1
    · have := (small g a).2.2 h0 h.le
      omega
    · exact h1
  · exact hp

theorem linked_iff (he : I.d1 = I.d2) (g : Count X P) (e : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e) (ho : OnlyHigh X e) :
    Linked g e ↔ ∃ q : Routing tail head I.source I.terminal,
      pathLoad q = g.value ∧ FinalGood tail head X q ∧ Uses (I := I) e q := by
  rw [endpoint]
  constructor
  · rintro ⟨R,hR,hm⟩
    have hge := large g e hp hbig
    have hr : R.flow e = 1 := by
      have := R.flow_eq_zero_or_one e
      by_cases h2 : g.value e = 2
      · have := hm e (Or.inr ⟨rfl,h2⟩)
        omega
      obtain ⟨q,hq,hg⟩ := extend_third I.dag I.terminal_ne_source g.div_value R hR
      have hu : (q 0).flow e + (q 1).flow e + R.flow e = g.value e := by
        rw [← hg,pathLoad,hq]
      have := (q 0).flow_le_one e
      have := (q 1).flow_le_one e
      omega
    obtain ⟨q,_,hq,hgood,hu⟩ := label he g R hR (fun a ha => hm a (Or.inl ha))
      (fun a ha ha' => (ho R a ha ha').symm ▸ hge) e hr hbig
    exact ⟨q,hq,hgood,hu⟩
  · rintro ⟨q,hq,hg,huse⟩
    refine ⟨q 2,fun a => ?_,fun a ha => ?_⟩
    · rw [← hq,pathLoad]
      have := (q 0).flow_nonneg a
      have := (q 1).flow_nonneg a
      omega
    rcases ha with h|⟨rfl,h⟩
    · have hu := (abs_le.mp (hg a)).2
      rw [routingLoad,Fin.sum_univ_three] at hu
      change I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
        I.d3 * ((q 2).flow a : ℝ) - _ ≤ I.d1 at hu
      rw [← hq,pathLoad]
      have hn := mul_nonneg I.d3_pos.le
        (show (0:ℝ) ≤ (q 2).flow a by exact_mod_cast (q 2).flow_nonneg a)
      rcases (q 0).flow_eq_zero_or_one a with h0|h0 <;>
        rcases (q 1).flow_eq_zero_or_one a with h1|h1 <;>
        norm_num [h0,h1] at hu ⊢
      first | omega | linarith
    · rw [h,huse.1]
      decide


variable (X P)

/-- Extra integer restrictions can be charged to real losses. Only the
restrictions facing a given cut need to fit under its budget. -/
theorem pick (he : I.d1 = I.d2) (L U : A → ℤ) (l u : A → ℝ)
    (hL : ∀ a, ⌊shift X P a⌋ ≤ L a ∧
      ((L a : ℝ) - shift X P a) * I.d2 ≤ l a)
    (hU : ∀ a, U a ≤ ⌈shift X P a⌉ ∧
      (shift X P a - (U a : ℝ)) * I.d2 ≤ u a)
    (hLU : ∀ a, L a ≤ U a)
    (hs : ∀ S : Finset V, (∑ a ∈ inCut tail head S, l a) +
      (∑ a ∈ outCut tail head S, u a) < I.d2) :
    ∃ g : Count X P, ∀ a, L a ≤ g.value a ∧ g.value a ≤ U a := by
  have hb : ∑ v, allBalance I.source I.terminal v = 0 := by
    simp [allBalance,sum_add_distrib,sum_endpointBalance]
  have hc (S : Finset V) : ∑ v ∈ S, allBalance I.source I.terminal v ≤
      (∑ a ∈ outCut tail head S, U a) - ∑ a ∈ inCut tail head S, L a := by
    have hl := sum_le_sum (s := inCut tail head S) fun a _ => (hL a).2
    have hu := sum_le_sum (s := outCut tail head S) fun a _ => (hU a).2
    rw [← sum_mul,sum_sub_distrib] at hl hu
    have hadd := (add_le_add hl hu).trans_lt (hs S)
    rw [← add_mul] at hadd
    have hlt := (mul_lt_mul_iff_left₀ I.d2_pos).mp (hadd.trans_eq (one_mul I.d2).symm)
    apply Int.lt_add_one_iff.mp
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    simp_rw [← balance X P he]
    rw [crossing_identity]
    linarith
  obtain ⟨N,hN,hd⟩ := boundedTransshipment_of_cut tail head hLU hb hc
  let g : Count X P := ⟨fun a => ⟨N a,(hL a).1.trans (hN a).1,
    (hN a).2.trans (hU a).1⟩,hd⟩
  exact ⟨g,hN⟩

theorem cut_cover (he : I.d1 = I.d2) (T : Finset A)
    (hT : ∀ S : Finset V, loss X P (inCut tail head S ∩ T) < I.d2) :
    ∃ g : Count X P, ∀ a ∈ T, P.flow a ≤ g.value a := by
  let L (a : A) := if a ∈ T then max ⌊shift X P a⌋ (P.flow a) else ⌊shift X P a⌋
  let l (a : A) := if a ∈ T ∧ P.flow a = 1 ∧ X.aggregate a < I.d3
    then I.d3 - X.aggregate a else 0
  have hl (a : A) : 0 ≤ l a := by unfold l; split <;> grind
  have low (a : A) : ⌊shift X P a⌋ ≤ L a ∧
      ((L a : ℝ) - shift X P a) * I.d2 ≤ l a := by
    refine ⟨by unfold L; split <;> simp,?_⟩
    by_cases h : L a ≤ ⌊shift X P a⌋
    · have hh := (Int.cast_le (R := ℝ)).mpr h
      exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hh.trans (Int.floor_le _))) I.d2_pos.le).trans (hl a)
    have ht : a ∈ T := by by_contra hn; simp [L,hn] at h
    have hn := Int.floor_nonneg.mpr (nonneg X P a)
    have hp : P.flow a = 1 := by
      unfold L at h
      rw [if_pos ht] at h
      have := P.flow_eq_zero_or_one a
      omega
    have heq : L a = 1 := by
      unfold L at h ⊢
      rw [if_pos ht,hp] at h ⊢
      omega
    rw [heq,Int.cast_one,sub_mul,shift,hp,div_mul_cancel₀ _ I.d2_pos.ne']
    simp only [l,ht,hp,Int.cast_one,true_and]
    split <;> linarith
  have upper (a : A) : ⌈shift X P a⌉ ≤ ⌈shift X P a⌉ ∧
      (shift X P a - (⌈shift X P a⌉ : ℝ)) * I.d2 ≤ 0 :=
    ⟨le_rfl,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.le_ceil _)) I.d2_pos.le⟩
  have hu (a : A) : L a ≤ ⌈shift X P a⌉ := by
    have h := Int.floor_le_ceil (shift X P a)
    unfold L
    split
    · refine max_le h ?_
      by_cases h0 : P.flow a = 0
      · rw [h0]
        exact (Int.floor_nonneg.mpr (nonneg X P a)).trans h
      have hp := (P.flow_eq_zero_or_one a).resolve_left h0
      rw [hp]
      by_contra hbad
      have hw := Int.ceil_le.mp (show ⌈shift X P a⌉ ≤ 0 by omega)
      rw [shift,hp,Int.cast_one,Int.cast_zero,div_le_iff₀ I.d2_pos] at hw
      have ht : a ∈ T := by assumption
      have hne := hT {head a}
      obtain ⟨r,hr⟩ := I.dag
      have hs : tail a ≠ head a := by exact fun h => (hr a).ne (congrArg r h)
      have hg : a ∈ gaps X P (inCut tail head {head a} ∩ T) := by
        simp [gaps,inCut,hs,ht,hp]
        linarith [I.d2_pos]
      have hs' : I.d3 - X.aggregate a ≤ loss X P (inCut tail head {head a} ∩ T) :=
        single_le_sum (fun b hb => sub_nonneg.mpr (mem_filter.mp hb).2.2.le) hg
      linarith
    · exact h
  obtain ⟨g,hg⟩ := pick X P he _ _ _ _ low upper hu (by
    intro S
    simp only [sum_const_zero,add_zero]
    specialize hT S
    unfold loss gaps at hT
    rw [← filter_mem_eq_inter,filter_filter,sum_filter] at hT
    exact hT)
  exact ⟨g,fun a ha => le_trans (by simp [L,ha]) (hg a).1⟩


theorem cut_prescribed (he : I.d1 = I.d2) (e : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e)
    (h : ∀ S : Finset V, loss X P (inCut tail head S) < I.d2) :
    ∃ q : Routing tail head I.source I.terminal, q 2 = P ∧
      FinalGood tail head X q ∧ Uses (I := I) e q := by
  obtain ⟨g,hg⟩ := cut_cover X P he univ (by simpa)
  obtain ⟨q,hq,_,hgood,hu⟩ := label he g P (fun a => hg a (mem_univ _)) (by
    intro a hl
    rcases P.flow_eq_zero_or_one a with h0|h1
    · simpa [h0] using (small g a).2.2 h0 hl.le
    · rw [h1]
      exact (small g a).2.1 (by linarith [I.d3_pos]))
    (large g) e hp hbig
  exact ⟨q,hq,hgood,hu⟩

/-- Price of excluding every extra doubled arc below D in the shifted count. -/
noncomputable def cost (a : A) : ℝ :=
  if P.flow a = 1 ∧ X.aggregate a < I.d2 then max (X.aggregate a - I.d3) 0 else 0

theorem triple_count (he : I.d1 = I.d2) (e : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e)
    (h : ∀ S : Finset V, ∑ a ∈ outCut tail head S, cost X P a < I.d2 ∧
      (e ∈ inCut tail head S →
        ∑ a ∈ outCut tail head S, cost X P a < X.aggregate e - I.d2 - I.d3)) :
    ∃ g : Count X P, 3 ≤ g.value e ∧ ∀ a, X.aggregate a < I.d2 → g.value a ≤ 1 := by
  let L (a : A) := if a = e then max ⌊shift X P a⌋ 3 else ⌊shift X P a⌋
  let U (a : A) := if X.aggregate a < I.d2 then min ⌈shift X P a⌉ 1 else ⌈shift X P a⌉
  let l (a : A) := if a = e then 2 * I.d2 + I.d3 - X.aggregate e else 0
  have hn : 0 ≤ 2 * I.d2 + I.d3 - X.aggregate e := by
    linarith [Direct.total_bound X e]
  have hl (a : A) : ⌊shift X P a⌋ ≤ L a ∧
      ((L a : ℝ) - shift X P a) * I.d2 ≤ l a := by
    refine ⟨by unfold L; split <;> simp,?_⟩
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Int.floor_le (shift X P a))) I.d2_pos.le
    by_cases ha : a = e
    · subst a
      simp only [L,l,if_true]
      rcases le_total (3:ℤ) ⌊shift X P e⌋ with h3|h3
      · rw [max_eq_left h3]
        exact h0.trans hn
      · rw [max_eq_right h3,sub_mul,shift,hp,div_mul_cancel₀ _ I.d2_pos.ne']
        push_cast
        linarith
    · simpa [L,l,ha] using h0
  have hu (a : A) : U a ≤ ⌈shift X P a⌉ ∧
      (shift X P a - (U a : ℝ)) * I.d2 ≤ cost X P a := by
    refine ⟨by unfold U; split <;> simp,?_⟩
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Int.le_ceil (shift X P a))) I.d2_pos.le
    have hc : 0 ≤ cost X P a := by unfold cost; split <;> simp
    unfold U
    split
    · rename_i hx
      rcases le_total ⌈shift X P a⌉ (1:ℤ) with h1|h1
      · rw [min_eq_left h1]
        exact h0.trans hc
      · rw [min_eq_right h1,sub_mul,shift,div_mul_cancel₀ _ I.d2_pos.ne']
        rcases P.flow_eq_zero_or_one a with hp0|hp1
        · rw [hp0]
          push_cast
          linarith
        · rw [hp1]
          simp only [cost,hp1,hx,and_self,if_true]
          push_cast
          linarith [le_max_left (X.aggregate a - I.d3) (0:ℝ)]
    · exact h0.trans hc
  have hlu (a : A) : L a ≤ U a := by
    have hc := Int.floor_le_ceil (shift X P a)
    by_cases ha : a = e
    · subst a
      have h3 : 3 ≤ ⌈shift X P e⌉ := by
        by_contra hbad
        have hw := Int.ceil_le.mp (show ⌈shift X P e⌉ ≤ 2 by omega)
        rw [shift,hp,div_le_iff₀ I.d2_pos] at hw
        push_cast at hw
        linarith
      simp [L,U,show ¬ X.aggregate e < I.d2 by linarith [I.d3_pos],hc,h3]
    · simp only [L,ha,if_false,U]
      split
      · refine le_min hc (Int.floor_le_iff.mpr ?_)
        rw [shift,div_lt_iff₀ I.d2_pos]
        rcases P.flow_eq_zero_or_one a with h0|h0 <;> rw [h0] <;> push_cast <;>
          linarith [I.d3_pos,I.d2_pos]
      · exact hc
  obtain ⟨g,hg⟩ := pick X P he L U l _ hl hu hlu (by
    intro S
    simp only [l,sum_ite_eq']
    specialize h S
    split
    · rename_i hem
      linarith [h.2 hem]
    · simpa using h.1)
  exact ⟨g,le_trans (by simp [L]) (hg e).1,
    fun a ha => le_trans (hg a).2 (by simp [U,ha])⟩

theorem concentrate (he : I.d1 = I.d2) (e : A) (hp : P.flow e = 1)
    (hbig : I.d2 + I.d3 < X.aggregate e) (ho : OnlyHigh X e)
    (h : ∀ S : Finset V, ∑ a ∈ outCut tail head S, cost X P a < I.d2 ∧
      (e ∈ inCut tail head S →
        ∑ a ∈ outCut tail head S, cost X P a < X.aggregate e - I.d2 - I.d3)) :
    ∃ q : Routing tail head I.source I.terminal,
      3 ≤ pathLoad q e ∧ FinalGood tail head X q ∧ Uses (I := I) e q := by
  obtain ⟨g,h3,hg⟩ := triple_count X P he e hp hbig h
  have ht : Linked g e := by
    rintro a ⟨⟨ha|⟨rfl,heq⟩,h2⟩,_⟩
    · have := hg a ha
      omega
    · omega
  obtain ⟨q,hq,hgood,huse⟩ := (linked_iff he g e hp hbig ho).mp ht
  exact ⟨q,by rw [hq]; exact h3,hgood,huse⟩

end Msverify.K3.Independent.Suffix
