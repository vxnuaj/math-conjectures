/- Rounding two private demands while dropping up to one unit of other load. -/
import Msverify.K3.Q2.JointFractional
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.Omit

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u w : V} {x : A → ℝ} {a b D : ℝ}

/-- Every positive-support path to the specified vertex is eligible. -/
def Supported (x : A → ℝ) (p : DirectedPath tail head s u) : Prop :=
  ∀ e, p.flow e = 1 → 0 < x e

/-- One path visits all eligible arcs above a threshold. -/
def Covers (x : A → ℝ) (c : ℝ) (q : DirectedPath tail head s u) : Prop :=
  Supported x q ∧ ∀ p : DirectedPath tail head s u, Supported x p →
    ∀ e, p.flow e = 1 → c ≤ x e → q.flow e = 1

omit [Fintype V] in
theorem closed_path (p : DirectedPath tail head s u) (hp : Supported x p)
    (S : Finset V) (ho : ∀ e ∈ outCut tail head S, ¬0 < x e)
    (e : A) (he : e ∈ inCut tail head S) (h : p.flow e = 1) :
    s ∉ S ∧ u ∈ S := by
  have eq := crossing_identity tail head p.flow S
  simp_rw [p.div_flow] at eq
  have zero : ∑ f ∈ outCut tail head S, p.flow f = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    exact (p.flow_eq_zero_or_one f).resolve_right fun h' => ho f hf (hp f h')
  have pos : 1 ≤ ∑ f ∈ inCut tail head S, p.flow f :=
    h.ge.trans (Finset.single_le_sum (f := p.flow) (fun f _ => p.flow_nonneg f) he)
  rw [zero,sum_endpointBalance] at eq
  split_ifs at eq <;> simp_all
  omega

/-- Transshipment proof of the heavy path lemma. Only the closed cuts matter. -/
theorem covers (hg : IsRankedDAG tail head) (hu : u ≠ s) (hx : ∀ e, 0 ≤ x e)
    (c : ℝ) (hc : 0 < c)
    (hclosed : ∀ S : Finset V, (∀ e ∈ outCut tail head S, ¬0 < x e) →
      (s ∈ S → u ∈ S) ∧ (∑ e ∈ inCut tail head S, x e) < 2*c) :
    ∃ q : DirectedPath tail head s u, Covers x c q := by
  classical
  let H (e : A) := c ≤ x e ∧ ∃ p : DirectedPath tail head s u, Supported x p ∧ p.flow e = 1
  let L (e : A) : ℤ := if H e then 1 else 0
  let U (e : A) : ExtendedUpper := if 0 < x e then none else some 0
  have vl : ExtendedBoundsValid L U := by
    intro e
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn
    by_cases he : 0 < x e
    · simp [U,he] at hn
    have h : ¬H e := fun hh => he (hc.trans_le hh.1)
    simp [U,he] at hn
    simp [L,h,← hn]
  have cut : ExtendedHoffmanCutCondition tail head L U (endpointBalance s u 1) := by
    intro S
    by_cases h : ∃ e ∈ outCut tail head S, 0 < x e
    · obtain ⟨e,he,hx'⟩ := h
      exact Or.inl ⟨e,he,if_pos hx'⟩
    right
    have ho (e) (he : e ∈ outCut tail head S) : ¬0 < x e := fun hn => h ⟨e,he,hn⟩
    obtain ⟨hs,hi⟩ := hclosed S ho
    have zero : ∑ e ∈ outCut tail head S, (U e).getD 0 = 0 :=
      Finset.sum_eq_zero fun e he => by simp [U,ho e he]
    rw [zero,sum_endpointBalance]
    by_cases hex : ∃ e ∈ inCut tail head S, H e
    · obtain ⟨e,he,_,p,hp,hpe⟩ := hex
      obtain ⟨h1,h2⟩ := closed_path p hp S ho e he hpe
      have hb : (∑ f ∈ inCut tail head S, (L f : ℝ)) * c < 2*c := by
        rw [Finset.sum_mul]
        refine lt_of_le_of_lt (Finset.sum_le_sum fun f _ => ?_) hi
        by_cases hf : H f
        · simpa [L,hf] using hf.1
        · simpa [L,hf] using hx f
      have hle : ∑ f ∈ inCut tail head S, L f < 2 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hc).mp hb
      rw [if_neg h1,if_pos h2]
      omega
    have h0 : ∑ e ∈ inCut tail head S, L e = 0 :=
      Finset.sum_eq_zero fun e he => if_neg (fun hn => hex ⟨e,he,hn⟩)
    rw [h0]
    split_ifs <;> first | omega | contradiction | exact (‹u ∉ S› (hs ‹s ∈ S›)).elim
  obtain ⟨y,hy,hb⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head hu hg y
    (fun e => (vl e).1.trans (hy e).1) hb
  refine ⟨q,fun e he => ?_,fun p hp e he ht => ?_⟩
  · by_contra h
    have hh := (hy e).2 0 (if_neg h)
    rw [hq,he] at hh
    omega
  have h : H e := ⟨ht,p,hp,he⟩
  have hh := (hy e).1
  rw [hq] at hh
  exact (q.flow_le_one e).antisymm (by simpa [L,h] using hh)


/-- Enough for dropping any family of extra demands of total at most D.
The residual is the sum of their signed endpoint balances on S. -/
structure Input (tail head : A → V) (s u w : V) (x : A → ℝ) (a b D r : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  ap : 0 < a
  bp : 0 < b
  au : a ≤ D
  bu : b ≤ D
  ru : r ≤ D
  cut : ∀ S : Finset V, ∃ z : ℝ,
    (if s ∈ S then 0 ≤ z ∧ z ≤ r else -r ≤ z ∧ z ≤ 0) ∧
    ∑ v ∈ S, div tail head x v =
      ((if s ∈ S then a else 0) - if u ∈ S then a else 0) +
      ((if s ∈ S then b else 0) - if w ∈ S then b else 0) + z

variable {r : ℝ}

omit [Fintype V] [DecidableEq A] in
theorem Input.swap (h : Input tail head s u w x a b D r) :
    Input tail head s w u x b a D r := by
  refine ⟨h.nn,h.bp,h.ap,h.bu,h.au,h.ru,fun S => ?_⟩
  obtain ⟨z,hz,he⟩ := h.cut S
  exact ⟨z,hz,by rw [he,add_comm (_ - _) (_ - _)]⟩

theorem Input.cover (h : Input tail head s u w x a b D r) (hg : IsRankedDAG tail head)
    (hu : u ≠ s) : ∃ q : DirectedPath tail head s u, Covers x (D+a) q := by
  refine covers hg hu h.nn _ (add_pos (h.ap.trans_le h.au) h.ap) ?_
  intro S ho
  obtain ⟨z,hz,he⟩ := h.cut S
  have hz' : ∑ e ∈ outCut tail head S, x e = 0 :=
    Finset.sum_eq_zero fun e he => (not_lt.mp (ho e he)).antisymm (h.nn e)
  rw [crossing_identity,hz'] at he
  have hn : 0 ≤ ∑ e ∈ inCut tail head S, x e := Finset.sum_nonneg fun e _ => h.nn e
  constructor
  · intro hs
    by_contra hu'
    rw [if_pos hs] at hz
    rw [if_pos hs,if_pos hs,if_neg hu'] at he
    split_ifs at he <;> linarith [h.ap,h.bp]
  split_ifs at he hz <;> linarith [h.ap,h.bp,h.bu,h.ru]

omit [DecidableEq A] in
theorem Input.bound (h : Input tail head s u w x a b D r) (hg : IsRankedDAG tail head)
    (e : A) : x e ≤ a + b + r := by
  obtain ⟨ρ,hρ⟩ := hg
  let S := Finset.univ.filter fun v => ρ v ≤ ρ (tail e)
  have he : e ∈ outCut tail head S := by simp [outCut,S,not_le,hρ e]
  have hi : inCut tail head S = ∅ := by
    ext f
    simp [inCut,S]
    have hf := hρ f
    omega
  have hb := Finset.single_le_sum (f := x) (fun f _ => h.nn f) he
  obtain ⟨z,hz,hs⟩ := h.cut S
  rw [crossing_identity,hi,Finset.sum_empty] at hs
  split_ifs at hs hz <;> linarith [h.ap,h.bp]

/-- At the endpoint, allow a downward step also at positive integers. -/
noncomputable def low (z : ℝ) := max 0 (⌈z⌉ - 1 : ℤ)

omit [DecidableEq A] in
theorem lower_endpoint (z : A → ℝ) (hn : ∀ e, 0 ≤ z e) (B : V → ℤ)
    (hb : ∑ v, B v = 0)
    (hc : ∀ S : Finset V, (∑ v ∈ S, B v : ℤ) ≤ ∑ v ∈ S, div tail head z v ∨
      ((∑ v ∈ S, B v) ≤ 0 ∧
       (∑ v ∈ S, B v : ℤ) ≤ ∑ v ∈ S, div tail head z v + (1:ℝ))) :
    ∃ N : A → ℤ, (∀ e, low (z e) ≤ N e ∧ N e ≤ ⌈z e⌉) ∧
      ∀ v, div tail head N v = B v := by
  apply boundedTransshipment_of_cut tail head (lower := fun e => low (z e)) (fun e => max_le (Int.ceil_nonneg (hn e))
    (sub_le_self _ (by decide))) hb
  intro S
  have ho : ∑ e ∈ outCut tail head S, z e ≤ ∑ e ∈ outCut tail head S, (⌈z e⌉ : ℝ) :=
    Finset.sum_le_sum fun _ _ => Int.le_ceil _
  have hl (e) (_ : e ∈ inCut tail head S) : (low (z e) : ℝ) ≤ z e := by
    unfold low
    push_cast
    exact max_le (hn e) (by linarith [Int.ceil_lt_add_one (z e)])
  rcases hc S with hz|⟨h0,hz⟩
  · rw [crossing_identity] at hz
    exact_mod_cast hz.trans (sub_le_sub ho (Finset.sum_le_sum hl))
  by_cases h : ∃ e ∈ inCut tail head S, 0 < z e
  · obtain ⟨e,he,he'⟩ := h
    have hi : ∑ f ∈ inCut tail head S, (low (z f) : ℝ) < ∑ f ∈ inCut tail head S, z f := by
      refine Finset.sum_lt_sum hl ⟨e,he,?_⟩
      unfold low
      push_cast
      exact max_lt he' (by linarith [Int.ceil_lt_add_one (z e)])
    rw [crossing_identity] at hz
    have ht : (∑ v ∈ S, B v : ℤ) < (∑ e ∈ outCut tail head S, (⌈z e⌉ : ℝ)) -
        (∑ f ∈ inCut tail head S, (low (z f) : ℝ)) + 1 := by linarith
    apply Int.lt_add_one_iff.mp
    exact_mod_cast ht
  have hi : ∑ f ∈ inCut tail head S, low (z f) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have he' : z e = 0 := (not_lt.mp (fun hn => h ⟨e,he,hn⟩)).antisymm (hn e)
    simp [he',low]
  rw [hi,sub_zero]
  exact h0.trans (Finset.sum_nonneg fun e _ => Int.ceil_nonneg (hn e))


noncomputable def aug (x : A → ℝ) (a b D : ℝ) (p : DirectedPath tail head s u)
    (q : DirectedPath tail head s w) (e : A) : ℝ :=
  (x e + (D-a)*(p.flow e : ℝ) + (D-b)*(q.flow e : ℝ))/D

noncomputable def supply (s u w v : V) := endpointBalance s u 1 v + endpointBalance s w 1 v

theorem Input.cut_aug (h : Input tail head s u w x a b D r)
    (p : DirectedPath tail head s u) (q : DirectedPath tail head s w) (S : Finset V) :
    ∃ z : ℝ, (if s ∈ S then 0 ≤ z ∧ z ≤ r else -r ≤ z ∧ z ≤ 0) ∧
      ∑ v ∈ S, div tail head (aug x a b D p q) v =
      (∑ v ∈ S, supply s u w v : ℤ) + z / D := by
  have hp := h.ap.trans_le h.au
  obtain ⟨z,hz,he⟩ := h.cut S
  refine ⟨z,hz,?_⟩
  have hd (v) : div tail head (aug x a b D p q) v =
      (div tail head x v + realEndpointBalance s u (D-a) v +
        realEndpointBalance s w (D-b) v)/D := by
    rw [← p.real_div_smul tail head,← q.real_div_smul tail head]
    simp only [div,aug,← Finset.sum_div,Finset.sum_add_distrib,← sub_div]
    ring
  simp only [hd,supply,← Finset.sum_div,Finset.sum_add_distrib,sum_endpointBalance,he]
  rw [sum_realEndpointBalance s u (D-a) S,sum_realEndpointBalance s w (D-b) S]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem Input.round (h : Input tail head s u w x a b D r)
    (p : DirectedPath tail head s u) (q : DirectedPath tail head s w) :
    ∃ N : A → ℤ, (∀ e, 0 ≤ N e ∧ (N e : ℝ) < aug x a b D p q e + 1 ∧
      aug x a b D p q e ≤ (N e : ℝ) + 1 ∧ (r < D → aug x a b D p q e < (N e : ℝ) + 1)) ∧
      ∀ v, div tail head N v = supply s u w v := by
  let y := aug x a b D p q
  have hp := h.ap.trans_le h.au
  have hn (e) : 0 ≤ y e := div_nonneg
    (add_nonneg (add_nonneg (h.nn e) (mul_nonneg (sub_nonneg.mpr h.au)
      (by exact_mod_cast p.flow_nonneg e)))
      (mul_nonneg (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e))) hp.le
  have hb : ∑ v, supply s u w v = 0 := by
    simp [supply,Finset.sum_add_distrib,sum_endpointBalance]
  have up (e) (n : ℤ) (hu : n ≤ ⌈y e⌉) : (n : ℝ) < y e + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hu) (Int.ceil_lt_add_one (y e))
  by_cases hr : r < D
  · obtain ⟨N,hN,hd⟩ := Caps.near (tail := tail) (head := head) y _ hb (by
      intro S
      obtain ⟨z,hz,he⟩ := h.cut_aug p q S
      have hz' : -1 < z / D := (lt_div_iff₀ hp).mpr (by split_ifs at hz <;> linarith)
      rw [show y = _ from rfl,he]
      linarith)
    refine ⟨N,fun e => ?_,hd⟩
    have ht := Int.floor_le_iff.mp (hN e).1
    exact ⟨(Int.floor_nonneg.mpr (hn e)).trans (hN e).1,up e _ (hN e).2,ht.le,fun _ => ht⟩
  obtain ⟨N,hN,hd⟩ := lower_endpoint (tail := tail) (head := head) y hn _ hb (by
    intro S
    obtain ⟨z,hz,he⟩ := h.cut_aug p q S
    change ∑ v ∈ S, div tail head y v = _ at he
    rw [he]
    by_cases hs : s ∈ S
    · rw [if_pos hs] at hz
      exact Or.inl (le_add_of_nonneg_right (div_nonneg hz.1 hp.le))
    rw [if_neg hs] at hz
    have hz' : -1 ≤ z / D := (le_div_iff₀ hp).mpr (by linarith [h.ru])
    right
    refine ⟨?_,by linarith⟩
    simp only [supply,Finset.sum_add_distrib,sum_endpointBalance,if_neg hs]
    split_ifs <;> omega)
  refine ⟨N,fun e => ?_,hd⟩
  obtain ⟨hl,hu⟩ := hN e
  have hx : ⌈y e⌉ ≤ N e + 1 := by
    unfold low at hl
    omega
  refine ⟨(le_max_left _ _).trans hl,up e _ hu,?_,fun he => (hr he).elim⟩
  simpa [y] using Int.ceil_le.mp hx


theorem Input.omit (h : Input tail head s u w x a b D r) (hg : IsRankedDAG tail head)
    (hu : u ≠ s) (hw : w ≠ s) :
    ∃ P : DirectedPath tail head s u, ∃ Q : DirectedPath tail head s w,
    Supported x P ∧ Supported x Q ∧ ∀ e,
      let y := a*(P.flow e : ℝ) + b*(Q.flow e : ℝ)
      y < x e + D ∧ x e ≤ y + D ∧ (r < D → x e < y + D) := by
  have hp := h.ap.trans_le h.au
  obtain ⟨p,hp'⟩ := h.cover hg hu
  obtain ⟨q,hq'⟩ := h.swap.cover hg hw
  obtain ⟨N,hN,hd⟩ := h.round p q
  obtain ⟨P,Q,hPQ⟩ := Q2.JointFractional.two_paths tail head hg hu hw
    (fun e => (hN e).1) hd
  have hs (e) (he : 1 ≤ N e) : 0 < x e := by
    by_contra h'
    have h1 := (p.flow_eq_zero_or_one e).resolve_right fun h => h' (hp'.1 e h)
    have h2 := (q.flow_eq_zero_or_one e).resolve_right fun h => h' (hq'.1 e h)
    have ht := (hN e).2.1
    have hz : x e = 0 := (not_lt.mp h').antisymm (h.nn e)
    have hn : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast he
    simp [aug,h1,h2,hz] at ht
    linarith
  have hP : Supported x P := fun e he => hs e (by rw [← hPQ,he]; exact le_add_of_nonneg_right (Q.flow_nonneg e))
  have hQ : Supported x Q := fun e he => hs e (by rw [← hPQ,he]; exact le_add_of_nonneg_left (P.flow_nonneg e))
  refine ⟨P,Q,hP,hQ,fun e => ?_⟩
  obtain ⟨_,hi,hl,hl'⟩ := hN e
  let z := x e + (D-a)*(p.flow e : ℝ) + (D-b)*(q.flow e : ℝ)
  have lower : x e ≤ z := le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.au)
    (by exact_mod_cast p.flow_nonneg e))) (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.bu)
    (by exact_mod_cast q.flow_nonneg e)))
  have upper : z ≤ x e + (D-a) + (D-b) :=
    add_le_add (add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr h.au)
      (by exact_mod_cast p.flow_le_one e))) (mul_le_of_le_one_right (sub_nonneg.mpr h.bu)
      (by exact_mod_cast q.flow_le_one e))
  have hz : ((N e : ℝ)-1)*D < z := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hi)
  have hz' : z ≤ ((N e : ℝ)+1)*D := (div_le_iff₀ hp).mp hl
  have hz'' (hr : r < D) : z < ((N e : ℝ)+1)*D := (div_lt_iff₀ hp).mp (hl' hr)
  have hh : (P.flow e = 1 → D+a ≤ x e → x e + (D-a) ≤ z) ∧
      (Q.flow e = 1 → D+b ≤ x e → x e + (D-b) ≤ z) := by
    constructor
    · intro he hx
      have eq := hp'.2 P hP e he hx
      have hn := mul_nonneg (sub_nonneg.mpr h.bu) (show 0 ≤ (q.flow e : ℝ) by exact_mod_cast q.flow_nonneg e)
      unfold z
      rw [eq,Int.cast_one]
      linarith
    · intro he hx
      have eq := hq'.2 Q hQ e he hx
      have hn := mul_nonneg (sub_nonneg.mpr h.au) (show 0 ≤ (p.flow e : ℝ) by exact_mod_cast p.flow_nonneg e)
      unfold z
      rw [eq,Int.cast_one]
      linarith
  have hcap := h.bound hg e
  have hA := h.au
  have hB := h.bu
  have hr := h.ru
  have hE : (P.flow e = 1 ∨ Q.flow e = 1) → 0 < x e := Or.rec (hP e) (hQ e)
  have hnn := h.nn e
  rcases P.flow_eq_zero_or_one e with he|he <;> rcases Q.flow_eq_zero_or_one e with hf|hf <;>
    rw [← hPQ,he,hf] at hz hz' hz'' <;>
    norm_num [he,hf] at hz hz' hz'' hh hE ⊢ <;> grind


/-- Keep only the private paths. All other destinations may be anywhere. -/
theorem omit_family {J : Type*} [Fintype J] {t : J → V} {d : J → ℝ}
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hw : w ≠ s)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ D) (hb' : b ≤ D)
    (hd : ∀ j, 0 ≤ d j) (hr : ∑ j, d j ≤ D)
    (hn : ∀ e, 0 ≤ x e)
    (hx : ∀ v, div tail head x v = realEndpointBalance s u a v +
      realEndpointBalance s w b v + multiflowBalance s t d v) :
    ∃ P : DirectedPath tail head s u, ∃ Q : DirectedPath tail head s w,
    Supported x P ∧ Supported x Q ∧ ∀ e,
      let y := a*(P.flow e : ℝ) + b*(Q.flow e : ℝ)
      y < x e + D ∧ x e ≤ y + D ∧ (∑ j, d j < D → x e < y + D) := by
  have h : Input tail head s u w x a b D (∑ j, d j) := by
    refine ⟨hn,ha,hb,ha',hb',hr,fun S => ?_⟩
    refine ⟨∑ j, ((if s ∈ S then d j else 0) - if t j ∈ S then d j else 0),?_,?_⟩
    · by_cases hs : s ∈ S
      · rw [if_pos hs]
        constructor
        · refine Finset.sum_nonneg fun j _ => ?_
          rw [if_pos hs]
          split <;> linarith [hd j]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [if_pos hs]
        split <;> linarith [hd j]
      rw [if_neg hs,← Finset.sum_neg_distrib]
      constructor
      · refine Finset.sum_le_sum fun j _ => ?_
        rw [if_neg hs]
        split <;> linarith [hd j]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [if_neg hs]
      split <;> linarith [hd j]
    simp only [hx,multiflowBalance,Finset.sum_add_distrib,sum_realEndpointBalance]
    rw [Finset.sum_comm (s := S)]
    simp_rw [sum_realEndpointBalance]
  exact h.omit hg hu hw

end Msverify.K3.Omit
