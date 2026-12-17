/- Force two paths through a large frontier arc, allowing prefix replacement. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Frontier

open Q2.JointFractional Direct

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H : A}

/-- An initial set immediately before a large arc, with every sink still outside. -/
structure Split (X : K3FractionalFlow tail head I) (C : Finset V) (H : A) : Prop where
  tied : I.d1 = I.d2
  init : ∀ a, head a ∈ C → tail a ∈ C
  src : I.source ∈ C
  dest : ∀ i, I.terminal i ∉ C
  left : tail H ∈ C
  right : head H ∉ C
  high : I.d2 + I.d3 < X.aggregate H

theorem Split.early_exit (h : Split X C H) {S : Finset V} (hs : I.source ∈ S)
    (ht : tail H ∉ S) : ∃ a ∈ outCut tail head S, head a ∈ C := by
  by_contra hno
  let T := C \ S
  have hi : inCut tail head T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    simp only [T,inCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff] at ha
    have ht' : tail a ∈ S := by by_contra hn; exact ha.1 ⟨h.init a ha.2.1,hn⟩
    exact hno ⟨a,by simp [outCut,ht',ha.2.2],ha.2.1⟩
  have hH : H ∈ outCut tail head T := by simp [outCut,T,h.left,ht,h.right]
  have hh := Finset.single_le_sum (f := X.aggregate)
    (fun e _ => (X.isFractional tail head).1 e) hH
  have eq := X.aggregate_cut_identity T
  have hne : I.source ∉ T := by simp [T,hs]
  have hnt (i) : I.terminal i ∉ T := by simp [T,h.dest i]
  rw [hi,Finset.sum_empty,if_neg hne,if_neg (hnt 0),if_neg (hnt 1),if_neg (hnt 2)] at eq
  linarith [h.high,I.d2_pos,I.d3_pos]

noncomputable def lower (X : K3FractionalFlow tail head I) (H a : A) : ℤ :=
  if a = H then max 2 ⌊z X a⌋ else ⌊z X a⌋

noncomputable def upper (X : K3FractionalFlow tail head I) (C : Finset V) (a : A) :
    ExtendedUpper := if head a ∈ C then none else some ⌈z X a⌉

theorem Split.large (h : Split X C H) : 1 < z X H := by
  rw [z,ForcedFull.mass,h.tied,sub_self,zero_mul,sub_zero,lt_div_iff₀ I.d2_pos]
  linarith [h.high,I.d3_pos]

theorem Split.valid (h : Split X C H) : ExtendedBoundsValid (lower X H) (upper X C) := by
  intro a
  have hz := Int.floor_nonneg.mpr (bounds X a).1
  refine ⟨by unfold lower; split <;> omega,?_⟩
  intro u hu
  unfold upper at hu
  split at hu
  · contradiction
  have he : ⌈z X a⌉ = u := Option.some.inj hu
  rw [← he]
  have := Int.floor_le_ceil (z X a)
  unfold lower
  split
  · subst a
    have ht : (1:ℤ) < ⌈z X H⌉ := Int.lt_ceil.mpr (by simpa using h.large)
    omega
  assumption

theorem Split.lower_sum (h : Split X C H) (T : Finset A) :
    (∑ e ∈ T, (lower X H e : ℝ)) < (∑ e ∈ T, z X e) + 1 ∧
    (H ∉ T → (∑ e ∈ T, (lower X H e : ℝ)) ≤ ∑ e ∈ T, z X e) := by
  have hs (S : Finset A) (hS : H ∉ S) :
      (∑ e ∈ S, (lower X H e : ℝ)) ≤ ∑ e ∈ S, z X e := by
    refine Finset.sum_le_sum fun e he => ?_
    have hn : e ≠ H := by rintro rfl; contradiction
    simpa [lower,hn] using Int.floor_le (z X e)
  refine ⟨?_,hs T⟩
  by_cases ht : H ∈ T
  · have hb : (lower X H H : ℝ) < z X H + 1 := by
      simp only [lower,if_true,Int.cast_max,Int.cast_ofNat]
      exact max_lt (by linarith [h.large]) (by linarith [Int.floor_le (z X H)])
    rw [← Finset.add_sum_erase T _ ht,← Finset.add_sum_erase T (z X) ht]
    linarith [hs (T.erase H) (Finset.notMem_erase _ _)]
  linarith [hs T ht]

theorem Split.cut (h : Split X C H) :
    ExtendedHoffmanCutCondition tail head (lower X H) (upper X C)
      (allBalance I.source I.terminal) := by
  intro S
  by_cases hex : ∃ e ∈ outCut tail head S, head e ∈ C
  · obtain ⟨e,he,ht⟩ := hex
    exact Or.inl ⟨e,he,if_pos ht⟩
  right
  have ho : ∑ e ∈ outCut tail head S, z X e ≤
      ∑ e ∈ outCut tail head S, ((upper X C e).getD 0 : ℝ) := by
    refine Finset.sum_le_sum fun e he => ?_
    have hf : head e ∉ C := fun hh => hex ⟨e,he,hh⟩
    simpa [upper,hf] using Int.le_ceil (z X e)
  obtain ⟨hl,h0⟩ := h.lower_sum (inCut tail head S)
  have hb := Direct.balance X S
  have hh : (∑ v ∈ S, allBalance I.source I.terminal v : ℤ) <
      (∑ e ∈ outCut tail head S, ((upper X C e).getD 0 : ℝ)) -
      (∑ e ∈ inCut tail head S, (lower X H e : ℝ)) + 1 := by
    by_cases hs : I.source ∈ S
    · have hn : H ∉ inCut tail head S := by
        intro he
        exact hex (h.early_exit hs (Finset.mem_filter.mp he).2.1)
      have hg : (∑ v ∈ S, allBalance I.source I.terminal v : ℤ) <
          ∑ v ∈ S, div tail head (z X) v + (1:ℝ) := by
        rw [← mul_lt_mul_iff_left₀ I.d2_pos,add_mul,hb]
        split_ifs <;> linarith [I.d3_pos,I.d3_le_d2]
      rw [crossing_identity] at hg
      linarith [h0 hn]
    have hg : (∑ v ∈ S, allBalance I.source I.terminal v : ℤ) ≤
        ∑ v ∈ S, div tail head (z X) v := by
      rw [← mul_le_mul_iff_left₀ I.d2_pos,hb,if_neg hs]
      split_ifs <;> linarith [I.d3_le_d2]
    rw [crossing_identity] at hg
    linarith
  apply Int.lt_add_one_iff.mp
  exact_mod_cast hh

/-- Count rounding from the frontier onward, including H. -/
theorem Split.round (h : Split X C H) :
    ∃ p : Routing tail head I.source I.terminal, 2 ≤ pathLoad p H ∧
      ∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉ := by
  obtain ⟨N,hr,hd⟩ := extendedBoundedTransshipment_of_cut tail head h.valid
    (by simp [allBalance,Finset.sum_add_distrib,sum_endpointBalance]) h.cut
  obtain ⟨p,hp⟩ := three_paths I.dag I.terminal_ne_source
    (fun e => (h.valid e).1.trans (hr e).1) hd
  refine ⟨p,?_,fun a ha => ?_⟩
  · rw [hp]
    exact le_trans (by simp [lower]) (hr H).1
  rw [hp]
  exact ⟨le_trans (by unfold lower; split <;> omega) (hr a).1,(hr a).2 _ (if_neg ha)⟩

/-- Local form of the count argument on the portion kept after the cut. -/
theorem local_bound (ht : I.d1 = I.d2) (p : Routing tail head I.source I.terminal)
    {a : A} (hn : ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉)
    (hx : (p 2).flow a = 1 → X.aggregate a ≤ I.d2 + I.d3) :
    |routingLoad tail head I.demand p a - X.aggregate a| ≤ I.d1 := by
  have hz : z X a * I.d2 = X.aggregate a := by
    rw [z,ForcedFull.mass,ht,sub_self,zero_mul,sub_zero,div_mul_cancel₀ _ I.d2_pos.ne']
  have hi : (pathLoad p a : ℝ) < z X a + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hn.2) (Int.ceil_lt_add_one (z X a))
  have hhi := mul_lt_mul_of_pos_right hi I.d2_pos
  have hlo := mul_lt_mul_of_pos_right (Int.floor_le_iff.mp hn.1) I.d2_pos
  rw [abs_le,ht,routingLoad,Fin.sum_univ_three]
  change -I.d2 ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - X.aggregate a ∧
    I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - X.aggregate a ≤ I.d2
  rw [ht]
  simp only [pathLoad,Int.cast_add] at hhi hlo
  rcases (p 2).flow_eq_zero_or_one a with h0|h1
  · rw [h0,Int.cast_zero] at hhi hlo ⊢
    constructor <;> linarith
  rw [h1,Int.cast_one] at hhi ⊢
  have h0 : 0 ≤ I.d2 * ((p 0).flow a : ℝ) :=
    mul_nonneg I.d2_pos.le (by exact_mod_cast (p 0).flow_nonneg a)
  have h2 : 0 ≤ I.d2 * ((p 1).flow a : ℝ) :=
    mul_nonneg I.d2_pos.le (by exact_mod_cast (p 1).flow_nonneg a)
  constructor <;> linarith [I.d3_le_d2,hx h1]

/-- After cutting, only the arcs with late tails are kept. -/
def Late (X : K3FractionalFlow tail head I) (C : Finset V)
    (p : Routing tail head I.source I.terminal) : Prop :=
  ∀ a, tail a ∉ C → |routingLoad tail head I.demand p a - X.aggregate a| ≤ I.d1

/-- Use the crossing identity to rule out any path arc ending after its sink. -/
theorem head_le {s t : V} {ρ : V → ℕ} (hr : ∀ a, ρ (tail a) < ρ (head a))
    (p : DirectedPath tail head s t) {a : A} (ha : p.flow a = 1) : ρ (head a) ≤ ρ t := by
  let S := Finset.univ.filter fun v => ρ v < ρ (head a)
  have hm : a ∈ outCut tail head S := by simp [S,outCut,hr a]
  have hn : inCut tail head S = ∅ := by
    ext e
    simp [S,inCut]
    have := hr e
    omega
  have hh := Finset.single_le_sum (f := p.flow) (fun e _ => p.flow_nonneg e) hm
  have he := crossing_identity tail head p.flow S
  simp_rw [p.div_flow] at he
  rw [sum_endpointBalance,hn,Finset.sum_empty] at he
  by_contra! h
  rw [if_pos (show t ∈ S by simp [S,h])] at he
  split at he <;> omega

/-- The last large arc before the light destination gives one admissible split.
If there is no such arc the count construction already gives a solution. -/
theorem select (X : K3FractionalFlow tail head I) (ht : I.d1 = I.d2) :
    (∃ p, FinalGood tail head X p) ∨
    ∃ C H, Split X C H ∧ ∀ p : Routing tail head I.source I.terminal,
      (∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉) → Late X C p := by
  obtain ⟨ρ,hr⟩ := I.dag
  let E := Finset.univ.filter fun a =>
    I.d2 + I.d3 < X.aggregate a ∧ ρ (head a) ≤ ρ (I.terminal 2)
  have mem (a : A) : a ∈ E ↔ I.d2 + I.d3 < X.aggregate a ∧
      ρ (head a) ≤ ρ (I.terminal 2) := by simp [E]
  by_cases h : E.Nonempty
  · right
    obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image E (fun a => ρ (head a)) h
    obtain ⟨hh,h2⟩ := (mem H).mp hH
    let C := Finset.univ.filter fun v => ρ v < ρ (head H)
    have left : tail H ∈ C := by simp [C,hr H]
    have right : head H ∉ C := by simp [C]
    have init (a) (ha : head a ∈ C) : tail a ∈ C := by
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      exact (hr a).trans ha
    have hi : inCut tail head C = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨_,hne,hm⟩ := Finset.mem_filter.mp he
      exact hne (init e hm)
    have hd : I.terminal 2 ∉ C := by simp [C,not_lt,h2]
    have hc := X.aggregate_cut_identity C
    have he := Finset.single_le_sum (f := X.aggregate)
      (fun e _ => (X.isFractional tail head).1 e)
      (show H ∈ outCut tail head C by simp [outCut,left,right])
    rw [hi,Finset.sum_empty,ht,if_neg hd] at hc
    have hs : I.source ∈ C ∧ I.terminal 0 ∉ C ∧ I.terminal 1 ∉ C := by
      split_ifs at hc <;> first | linarith [I.d2_pos,I.d3_pos] | tauto
    refine ⟨C,H,⟨ht,init,hs.1,?_,left,right,hh⟩,fun p hp a ha => ?_⟩
    · intro i
      fin_cases i
      · exact hs.2.1
      · exact hs.2.2
      exact hd
    apply local_bound ht p (hp a fun h => ha (init a h))
    intro h1
    by_contra! hhigh
    have hm := hmax a ((mem a).mpr ⟨hhigh,head_le hr (p 2) h1⟩)
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hr a).trans_le hm⟩)
  left
  obtain ⟨N,hN⟩ := Direct.exists_rounded X
  obtain ⟨p,hp⟩ := hN.paths
  refine ⟨p,fun a => local_bound ht p (by rw [hp]; exact hN.rows a) ?_⟩
  intro h1
  exact le_of_not_gt fun hhigh => h ⟨a,(mem a).mpr ⟨hhigh,head_le hr (p 2) h1⟩⟩

end Msverify.K3.Frontier
