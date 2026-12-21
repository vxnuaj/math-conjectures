/- A closed one-unit gap with support preservation and flexible outlet masses. -/
import Msverify.K3.Independent.RedPrefix

namespace Msverify.K3.Flexible

open Omit RedPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ}

noncomputable def high (t : ℝ) : ℤ := if 0 < t then ⌊t⌋ + 1 else 0

theorem high_bounds {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (high t : ℝ) ∧ (high t : ℝ) ≤ t+1 ∧ (0 < t → t < (high t : ℝ)) := by
  by_cases hp : 0 < t
  · have hu := Int.lt_floor_add_one t
    simp only [high,if_pos hp,Int.cast_add,Int.cast_one]
    exact ⟨hu.le,add_le_add_left (Int.floor_le t) _,fun _ => hu⟩
  have := ht.antisymm (not_lt.mp hp)
  simp [← this,high]

omit [DecidableEq A] in
/-- Allow a closed gap of one unit and preserve the positive support.
At exact integers both adjacent counts may be needed. -/
theorem weak_near (z : A → ℝ) (hn : ∀ e, 0 ≤ z e) (B : V → ℤ)
    (hb : ∑ v, B v = 0)
    (gap : ∀ S : Finset V, (∑ v ∈ S, B v : ℤ) ≤ ∑ v ∈ S, div tail head z v + (1:ℝ))
    (reach : ∀ S : Finset V, 0 < ∑ v ∈ S, B v → ∃ e ∈ outCut tail head S, 0 < z e) :
    ∃ N : A → ℤ, (∀ e, 0 ≤ N e ∧ (N e : ℝ) - 1 ≤ z e ∧ z e ≤ (N e : ℝ) + 1 ∧
      (0 < N e → 0 < z e)) ∧ ∀ v, div tail head N v = B v := by
  have hl (e) : (low (z e) : ℝ) ≤ z e := by
    unfold low
    push_cast
    exact max_le (hn e) (by linarith [Int.ceil_lt_add_one (z e)])
  have hu (e) := high_bounds (hn e)
  have val (e) : low (z e) ≤ high (z e) := by exact_mod_cast (hl e).trans (hu e).1
  have hc : ∀ S : Finset V, (∑ v ∈ S, B v) ≤ (∑ e ∈ outCut tail head S, high (z e)) -
      (∑ e ∈ inCut tail head S, low (z e)) := by
    intro S
    have h := gap S
    rw [crossing_identity] at h
    have lo : (∑ e ∈ inCut tail head S, (low (z e) : ℝ)) ≤ ∑ e ∈ inCut tail head S, z e :=
      Finset.sum_le_sum fun e _ => hl e
    have up (e) (_ : e ∈ outCut tail head S) := (hu e).1
    have enough (he : (∑ e ∈ outCut tail head S, z e) - (∑ e ∈ inCut tail head S, z e) <
        (∑ e ∈ outCut tail head S, (high (z e) : ℝ)) -
        (∑ e ∈ inCut tail head S, (low (z e) : ℝ))) :
        (∑ v ∈ S, B v) ≤ (∑ e ∈ outCut tail head S, high (z e)) -
        (∑ e ∈ inCut tail head S, low (z e)) := by
      apply Int.lt_add_one_iff.mp
      exact_mod_cast lt_of_le_of_lt h (add_lt_add_left he 1)
    by_cases hpos : 0 < ∑ v ∈ S, B v
    · obtain ⟨e,he,hp⟩ := reach S hpos
      apply enough
      linarith [Finset.sum_lt_sum up ⟨e,he,(hu e).2.2 hp⟩]
    by_cases hi : ∃ e ∈ inCut tail head S, 0 < z e
    · obtain ⟨e,he,hp⟩ := hi
      apply enough
      have hx : (low (z e) : ℝ) < z e := by
        unfold low
        push_cast
        exact max_lt hp (by linarith [Int.ceil_lt_add_one (z e)])
      linarith [Finset.sum_le_sum up, Finset.sum_lt_sum (fun e _ => hl e)
        (s := inCut tail head S) ⟨e,he,hx⟩]
    have hz : ∑ e ∈ inCut tail head S, low (z e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hz := (hn e).antisymm (not_lt.mp (fun hp => hi ⟨e,he,hp⟩))
      simp [← hz,low]
    rw [hz,sub_zero]
    exact (not_lt.mp hpos).trans (Finset.sum_nonneg fun e _ =>
      (le_max_left _ _).trans (val e))
  obtain ⟨N,hN,hd⟩ := boundedTransshipment_of_cut tail head val hb hc
  refine ⟨N,fun e => ?_,hd⟩
  obtain ⟨hl',hu'⟩ := hN e
  have hup : (N e : ℝ) ≤ z e + 1 :=
    le_trans (by exact_mod_cast hu') (hu e).2.1
  have hlow : ⌈z e⌉ ≤ N e + 1 := by unfold low at hl'; omega
  refine ⟨(le_max_left _ _).trans hl',by linarith,?_,fun he => ?_⟩
  · simpa using Int.ceil_le.mp hlow
  by_contra hzero
  rw [high,if_neg hzero] at hu'
  omega


/-- Arbitrary delivery distribution of total 2D+b, with mass at least b
at u, positive at f and at most D outside these two vertices. -/
structure Data (tail head : A → V) (s u f : V) (x : A → ℝ) (D b : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  bp : 0 < b
  bu : b ≤ D
  cut : ∀ S : Finset V, ∃ m : ℝ, 0 ≤ m ∧ m ≤ 2*D+b ∧
    (u ∉ S → m ≤ 2*D) ∧ (f ∉ S → m < 2*D+b) ∧
    (u ∉ S → f ∉ S → m ≤ D) ∧
    ∑ v ∈ S, div tail head x v = (if s ∈ S then 2*D+b else 0) - m

omit [Fintype V] [DecidableEq A] in
theorem Data.closed (h : Data tail head s u f x D b) (S : Finset V)
    (ho : ∀ e ∈ outCut tail head S, ¬0 < x e) :
    (s ∈ S → u ∈ S ∧ f ∈ S) ∧ ∑ e ∈ inCut tail head S, x e < 2*(D+b) := by
  obtain ⟨m,_,hm,hu,hf,_,he⟩ := h.cut S
  have hz : ∑ e ∈ outCut tail head S, x e = 0 :=
    Finset.sum_eq_zero fun e he => (not_lt.mp (ho e he)).antisymm (h.nn e)
  rw [crossing_identity,hz] at he
  have hn := Finset.sum_nonneg (s := inCut tail head S) (fun e _ => h.nn e)
  constructor
  · intro hs
    rw [if_pos hs] at he
    exact ⟨by by_contra hn'; linarith [hu hn',h.bp],by by_contra hn'; linarith [hf hn']⟩
  split at he <;> linarith [h.bp,h.bu]

theorem Data.count (h : Data tail head s u f x D b)
    (q : DirectedPath tail head s u) (hq : Supported x q) :
    ∃ N : A → ℤ, (∀ e, 0 ≤ N e ∧ (0 < N e → 0 < x e) ∧
      ((N e : ℝ)-1)*D ≤ x e + (D-b)*(q.flow e : ℝ) ∧
      x e + (D-b)*(q.flow e : ℝ) ≤ ((N e : ℝ)+1)*D) ∧
      ∀ v, div tail head N v = B s u f v := by
  have hp := h.bp.trans_le h.bu
  let z (e : A) := (x e + (D-b)*(q.flow e : ℝ))/D
  have gap (S : Finset V) :
      (∑ v ∈ S, B s u f v : ℤ) ≤ ∑ v ∈ S, div tail head z v + (1:ℝ) := by
    obtain ⟨m,_,hm,hu,hf,huf,he⟩ := h.cut S
    have hd (v) : div tail head z v =
        (div tail head x v + realEndpointBalance s u (D-b) v)/D := by
      rw [← q.real_div_smul tail head]
      simp only [div,z,← Finset.sum_div,Finset.sum_add_distrib,← sub_div]
      ring
    simp only [hd,B,← Finset.sum_div,Finset.sum_add_distrib,sum_endpointBalance,he]
    rw [sum_realEndpointBalance s u (D-b) S,← sub_le_iff_le_add,le_div_iff₀ hp]
    split_ifs <;> push_cast <;> first
      | linarith [h.bu]
      | linarith [hu ‹u ∉ S›]
      | linarith [huf ‹u ∉ S› ‹f ∉ S›]
  have hz (e) : x e ≤ x e + (D-b)*(q.flow e : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e))
  have hn (e) : 0 ≤ z e := div_nonneg ((h.nn e).trans (hz e)) hp.le
  have reach (S : Finset V) (hb : 0 < ∑ v ∈ S, B s u f v) :
      ∃ e ∈ outCut tail head S, 0 < z e := by
    by_contra hc
    have ho (e) (he : e ∈ outCut tail head S) : ¬0 < x e := fun hh =>
      hc ⟨e,he,div_pos (hh.trans_le (hz e)) hp⟩
    have := (h.closed S ho).1
    simp only [B,Finset.sum_add_distrib,sum_endpointBalance] at hb
    split_ifs at hb <;> first | omega | tauto
  obtain ⟨N,hN,hd⟩ := weak_near z hn _ (by simp [B,Finset.sum_add_distrib,sum_endpointBalance])
    gap reach
  refine ⟨N,fun e => ?_,hd⟩
  obtain ⟨h0,hl,hu,hp'⟩ := hN e
  refine ⟨h0,fun hh => ?_,(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hu⟩
  by_contra he
  have hq0 := (q.flow_eq_zero_or_one e).resolve_right fun h1 => he (hq e h1)
  have he0 := (not_lt.mp he).antisymm (h.nn e)
  simpa [z,hq0,he0] using hp' hh

/-- Route a light-heavy pair to u and another heavy to f, admitting equality
at both of the outlet mass thresholds. -/
theorem Data.route (h : Data tail head s u f x D b) (hg : IsRankedDAG tail head)
    (hu : u ≠ s) (hf : f ≠ s) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) - x e| ≤ D := by
  have hp := h.bp.trans_le h.bu
  obtain ⟨q,hq⟩ := Omit.covers hg hu h.nn (D+b) (add_pos hp h.bp)
    (fun S ho => ⟨fun hs => ((h.closed S ho).1 hs).1,(h.closed S ho).2⟩)
  obtain ⟨N,hN,hd⟩ := h.count q hq.1
  obtain ⟨P,Q,R,he⟩ := split_count hg hu hf (fun e => (hN e).1) hd
  have hs (e) (hn : 1 ≤ N e) : 0 < x e := (hN e).2.1 hn
  have hP : Supported x P := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hQ : Supported x Q := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := P.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hR : Supported x R := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := P.flow_nonneg e
    have := Q.flow_nonneg e
    omega
  refine ⟨P,Q,R,hP,hQ,hR,fun e => ?_⟩
  obtain ⟨hn,_,hl,hi⟩ := hN e
  have ey : b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) =
      D*(N e : ℝ) - (D-b)*(P.flow e : ℝ) := by
    rw [(he e).1]
    push_cast
    ring
  rw [abs_le,ey]
  have hlo : 0 ≤ (D-b)*(q.flow e : ℝ) :=
    mul_nonneg (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e)
  have hhi : (D-b)*(q.flow e : ℝ) ≤ D-b :=
    mul_le_of_le_one_right (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_le_one e)
  rcases P.flow_eq_zero_or_one e with h0|h1
  · rw [h0,Int.cast_zero,mul_zero,sub_zero]
    have hle : N e ≤ 1 := by have := (he e).2; omega
    have hle' : (N e : ℝ) ≤ 1 := by exact_mod_cast hle
    constructor <;> linarith [mul_le_mul_of_nonneg_left hle' hp.le,h.nn e]
  rw [h1,Int.cast_one,mul_one]
  refine ⟨?_,by linarith⟩
  by_cases hx : D+b ≤ x e
  · rw [hq.2 P hP e h1 hx,Int.cast_one,mul_one] at hi
    linarith
  have hle : 1 ≤ N e := by
    rw [(he e).1,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have h1n : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_left h1n hp.le]


/-- The distribution may include s. The two chosen vertices may agree. -/
theorem of_distribution (g : V → ℝ)
    (h0 : ∀ v, 0 ≤ g v) (total : ∑ v, g v = 2*D+b)
    (gu : b ≤ g u) (gf : 0 < g f)
    (other : ∑ v ∈ Finset.univ \ {u,f}, g v ≤ D)
    (hb : 0 < b) (hD : b ≤ D)
    (hn : ∀ e, 0 ≤ x e)
    (hx : ∀ v, div tail head x v = (if v = s then 2*D+b else 0) - g v)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) - x e| ≤ D := by
  apply Data.route _ hg hu hf
  refine ⟨hn,hb,hD,fun S => ?_⟩
  have sub (S T : Finset V) (hst : S ⊆ T) : ∑ v ∈ S, g v ≤ ∑ v ∈ T, g v :=
    Finset.sum_le_sum_of_subset_of_nonneg hst (fun v _ _ => h0 v)
  have add (v : V) (hv : v ∉ S) : g v + ∑ w ∈ S, g w ≤ 2*D+b := by
    rw [← Finset.sum_insert hv,← total]
    exact sub _ _ (Finset.subset_univ _)
  refine ⟨∑ v ∈ S, g v,Finset.sum_nonneg (fun v _ => h0 v),
    (sub _ _ (Finset.subset_univ _)).trans total.le,fun h => ?_,fun h => ?_,
    fun hu' hf' => ?_,?_⟩
  · linarith [add u h]
  · linarith [add f h]
  · refine le_trans (sub _ _ ?_) other
    intro v hv
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton]
    rintro (rfl|rfl) <;> contradiction
  simp only [hx,Finset.sum_sub_distrib,Finset.sum_ite_eq']

end Msverify.K3.Flexible
