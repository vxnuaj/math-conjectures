/-
An integral blue marginal avoiding all mid arcs can be kept in a
completion. The other two labels retain aggregate support. See
BlueCompletion.md for the exact scope, proof and hypothesis checks.
-/
import Msverify.K3.Q2.JointFractional

namespace Msverify.K3.Q2.BlueCompletion

open JointFractional

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Preserve every integer bound on the combined load of the two labels. -/
structure Rounded (g : A → ℝ) (n : A → ℤ) : Prop where
  lower : ∀ a (z : ℤ), (z : ℝ) ≤ g a → z ≤ n a
  upper : ∀ a (z : ℤ), g a ≤ (z : ℝ) → n a ≤ z

/-- Round a pair of real unit flows together. The two targets may coincide. -/
theorem roundPair {s u v : V} {b r : A → ℝ}
    (hdag : IsRankedDAG tail head) (hu : u ≠ s) (hv : v ≠ s)
    (hb : RealSTFlow tail head s u 1 b) (hr : RealSTFlow tail head s v 1 r) :
    ∃ q : DirectedPath tail head s u, ∃ w : DirectedPath tail head s v,
      Rounded (fun a => b a + r a) (fun a => q.flow a + w.flow a) := by
  let d := fun x => endpointBalance s u 1 x + endpointBalance s v 1 x
  have hd : ∑ x, d x = 0 := by
    simp [d, Finset.sum_add_distrib, sum_endpointBalance]
  have hdiv (x : V) : div tail head (fun a => b a + r a) x = (d x : ℝ) := by
    simp only [d, Int.cast_add, endpointBalance_one_cast, ← hb.2 x, ← hr.2 x,
      div, Finset.sum_add_distrib]
    ring
  obtain ⟨n, hbox, hn⟩ := exists_integral_floor_ceil_flow tail head
    (fun a => add_nonneg (hb.1 a) (hr.1 a)) hdiv hd
  have hp (a : A) : 0 ≤ n a :=
    (Int.floor_nonneg.mpr (add_nonneg (hb.1 a) (hr.1 a))).trans (hbox a).1
  obtain ⟨q, w, heq⟩ := two_paths tail head hdag hu hv hp hn
  refine ⟨q, w, ?_, ?_⟩
  · intro a z hz
    exact ((Int.le_floor.mpr hz).trans (hbox a).1).trans_eq (heq a).symm
  · intro a z hz
    exact (heq a).trans_le ((hbox a).2.trans (Int.ceil_le.mpr hz))

variable {s : V} {t : Fin 3 → V} {T M : A → Prop} {L : A → ℤ}
  {y : Fin 3 → A → ℝ}

omit [Fintype V] [Fintype A] [DecidableEq V] in
private theorem supported {u v : V} {b r : A → ℝ}
    {q : DirectedPath tail head s u} {w : DirectedPath tail head s v}
    (h : Rounded (fun a => b a + r a) (fun a => q.flow a + w.flow a)) (a : A)
    (ha : 0 < q.flow a ∨ 0 < w.flow a) : 0 < b a + r a := by
  by_contra! hj
  have hn : q.flow a + w.flow a ≤ 0 := h.upper a 0 (by simpa using hj)
  have := q.flow_nonneg a
  have := w.flow_nonneg a
  omega

/-- Fix the given first blue path as an actual path. Only the other two
labels can change, and their new arcs come from their combined support. -/
theorem fixFirst (hdag : IsRankedDAG tail head) (h1 : t 1 ≠ s) (h2 : t 2 ≠ s)
    (hf : Feasible tail head s t T M L y) (p : DirectedPath tail head s (t 0))
    (hp : ∀ a, y 0 a = (p.flow a : ℝ)) (hm : ∀ a, M a → p.flow a = 0) :
    ∃ P : Routing tail head s t, P 0 = p ∧ PathFeasible tail head s t T M L P ∧
      ∀ a, 0 < (P 1).flow a ∨ 0 < (P 2).flow a → 0 < y 1 a + y 2 a := by
  obtain ⟨q, r, h⟩ := roundPair tail head hdag h1 h2 (hf.unit 1) (hf.unit 2)
  refine ⟨triple (t := t) p q r, rfl, ⟨?_, ?_, ?_⟩, supported tail head h⟩
  · intro a
    change L a ≤ p.flow a + q.flow a + r.flow a
    have hx := h.lower a (L a - p.flow a) (by push_cast; linarith [hf.lower a, hp a])
    omega
  · intro a ha
    change p.flow a + q.flow a + r.flow a ≤ 1
    have hx := h.upper a (1 - p.flow a) (by push_cast; linarith [hf.thin a ha, hp a])
    omega
  · intro a ha
    change p.flow a + q.flow a ≤ 1
    rw [hm a ha, zero_add]
    exact q.flow_le_one a

/-- Second blue fixed, with the complementary support statement. -/
theorem fixSecond (hdag : IsRankedDAG tail head) (h0 : t 0 ≠ s) (h2 : t 2 ≠ s)
    (hf : Feasible tail head s t T M L y) (q : DirectedPath tail head s (t 1))
    (hq : ∀ a, y 1 a = (q.flow a : ℝ)) (hm : ∀ a, M a → q.flow a = 0) :
    ∃ P : Routing tail head s t, P 1 = q ∧ PathFeasible tail head s t T M L P ∧
      ∀ a, 0 < (P 0).flow a ∨ 0 < (P 2).flow a → 0 < y 0 a + y 2 a := by
  obtain ⟨p, r, h⟩ := roundPair tail head hdag h0 h2 (hf.unit 0) (hf.unit 2)
  refine ⟨triple (t := t) p q r, rfl, ⟨?_, ?_, ?_⟩, supported tail head h⟩
  · intro a
    change L a ≤ p.flow a + q.flow a + r.flow a
    have hx := h.lower a (L a - q.flow a) (by push_cast; linarith [hf.lower a, hq a])
    omega
  · intro a ha
    change p.flow a + q.flow a + r.flow a ≤ 1
    have hx := h.upper a (1 - q.flow a) (by push_cast; linarith [hf.thin a ha, hq a])
    omega
  · intro a ha
    change p.flow a + q.flow a ≤ 1
    rw [hm a ha, add_zero]
    exact p.flow_le_one a

/-- Integrality of one marginal, with no choice of a stored path required. -/
def Integral (b : A → ℝ) : Prop := ∃ f : A → ℤ, ∀ a, b a = (f a : ℝ)

private theorem path_of_integral {u : V} {b : A → ℝ}
    (hdag : IsRankedDAG tail head) (hu : u ≠ s)
    (hb : RealSTFlow tail head s u 1 b) (hint : Integral b) :
    ∃ p : DirectedPath tail head s u, ∀ a, b a = (p.flow a : ℝ) := by
  obtain ⟨f, hf⟩ := hint
  have hn (a : A) : 0 ≤ f a := by
    have hx := hb.1 a
    rw [hf] at hx
    exact_mod_cast hx
  have hd (v : V) : div tail head f v = endpointBalance s u 1 v := by
    apply Int.cast_injective (α := ℝ)
    rw [← div_intCast, endpointBalance_one_cast, ← hb.2, funext hf]
  obtain ⟨p, heq⟩ := exists_directedPath_eq_integerUnitFlow tail head hu hdag f hn hd
  exact ⟨p, fun a => by rw [hf, heq]⟩

/-- Strictness only on the mid rows suffices when either blue is integral. -/
theorem strictMid (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hf : Feasible tail head s t T M L y) (hm : ∀ a, M a → y 0 a + y 1 a < 1)
    (hint : Integral (y 0) ∨ Integral (y 1)) :
    ∃ P : Routing tail head s t, PathFeasible tail head s t T M L P := by
  rcases hint with h | h
  · obtain ⟨p, hp⟩ := path_of_integral tail head hdag (hne 0) (hf.unit 0) h
    have hz (a : A) (ha : M a) : p.flow a = 0 := by
      have hlt : (p.flow a : ℝ) < 1 := by linarith [hm a ha, hp a, (hf.unit 1).1 a]
      have hlt' : p.flow a < 1 := by exact_mod_cast hlt
      have := p.flow_nonneg a
      omega
    obtain ⟨P, _, hP, _⟩ := fixFirst tail head hdag (hne 1) (hne 2) hf p hp hz
    exact ⟨P, hP⟩
  · obtain ⟨q, hq⟩ := path_of_integral tail head hdag (hne 1) (hf.unit 1) h
    have hz (a : A) (ha : M a) : q.flow a = 0 := by
      have hlt : (q.flow a : ℝ) < 1 := by linarith [hm a ha, hq a, (hf.unit 0).1 a]
      have hlt' : q.flow a < 1 := by exact_mod_cast hlt
      have := q.flow_nonneg a
      omega
    obtain ⟨P, _, hP, _⟩ := fixSecond tail head hdag (hne 0) (hne 2) hf q hq hz
    exact ⟨P, hP⟩

theorem integral_of_unique {u : V} {b : A → ℝ}
    (hdag : IsRankedDAG tail head) (hu : u ≠ s)
    (hb : RealSTFlow tail head s u 1 b)
    (hunique : Subsingleton (DirectedPath tail head s u)) : Integral b := by
  obtain ⟨w, _, hsum, heq⟩ := hb.pathDecomposition tail head hdag hu zero_le_one
  have hp : Nonempty (DirectedPath tail head s u) := by
    by_contra! h
    simp at hsum
  obtain ⟨p⟩ := hp
  refine ⟨p.flow, fun a => ?_⟩
  calc
    b a = ∑ q, w q * (q.flow a : ℝ) := heq a
    _ = ∑ q, w q * (p.flow a : ℝ) := Finset.sum_congr rfl (fun q _ => by rw [hunique.elim q p])
    _ = (p.flow a : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- When either blue admits at most one path, a feasible strict-mid point
already forces that marginal to be the indicator of its unique path. -/
theorem strictMid_unique (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hf : Feasible tail head s t T M L y) (hm : ∀ a, M a → y 0 a + y 1 a < 1)
    (hu : Subsingleton (DirectedPath tail head s (t 0)) ∨
      Subsingleton (DirectedPath tail head s (t 1))) :
    ∃ P : Routing tail head s t, PathFeasible tail head s t T M L P :=
  strictMid tail head hdag hne hf hm <|
    hu.imp (integral_of_unique tail head hdag (hne 0) (hf.unit 0))
      (integral_of_unique tail head hdag (hne 1) (hf.unit 1))

variable {tail head} {I : K3Instance tail head}

/-- Direct literal application in the low-lower case. No abstract selection
principle or terminal injectivity is assumed. -/
theorem carrierPath_of_unique_blue (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1) (hlo : ∀ a, X.undiscountedLower a ≤ 1)
    (hu : Subsingleton (DirectedPath tail head I.source (I.terminal 0)) ∨
      Subsingleton (DirectedPath tail head I.source (I.terminal 1))) :
    ∃ N R, Foundation.CarrierPathFeasible X R N := by
  have hf := normalized_strict X hm hq hlo
  obtain ⟨p, hp⟩ := strictMid_unique tail head I.dag I.terminal_ne_source
    hf.toFeasible hf.mid_strict hu
  exact ⟨pathLoad p, p 2, (carrierPath_iff_triple X hq _ _).mpr ⟨p, rfl, rfl, hp⟩⟩

end Msverify.K3.Q2.BlueCompletion
