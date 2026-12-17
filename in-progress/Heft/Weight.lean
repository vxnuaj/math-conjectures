import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Heft
open Finset
-- Scale knot coordinates by 2520 = lcm(1,...,10), so all step
-- breakpoints are integers. Heights are in units of 1/(2520*1000).
abbrev Jump := ℤ × ℤ
def jumps : List Jump :=
 [(0,159),(2520,-3),(5040,22),(7560,48),(10080,36),(12600,-4),
  (17640,-98),(22680,-120),(25200,-80),(27720,-120),(32760,-98),
  (37800,-4),(40320,36),(42840,48),(45360,22),(47880,-3),(50400,159)]

def eval (l : List Jump) (x : ℝ) :=
  (l.map fun z => (z.2:ℝ) * max 0 (z.1-x)).sum
def W := eval jumps

def evalZ (l : List Jump) (x : ℤ) :=
  (l.map fun z => z.2 * max 0 (z.1-x)).sum

def clear (l : List Jump) (x y : ℝ) :=
  ∀ z ∈ l, (x ≤ z.1 ∧ y ≤ z.1) ∨ (z.1 ≤ x ∧ z.1 ≤ y)

def clearZ (l : List Jump) (x y : ℤ) :=
  l.all fun z => decide ((x ≤ z.1 ∧ y ≤ z.1) ∨ (z.1 ≤ x ∧ z.1 ≤ y))

lemma cast_eval (l : List Jump) (x : ℤ) : eval l x = (evalZ l x : ℝ) := by
  induction l with
  | nil => simp [eval,evalZ]
  | cons z l ih =>
    simp only [eval,evalZ,List.map_cons,List.sum_cons] at *
    rw [ih]
    push_cast
    rfl

lemma cast_clear {l : List Jump} {x y : ℤ} (h : clearZ l x y = true) : clear l x y := by
  simp only [clearZ,List.all_eq_true,decide_eq_true_eq] at h
  intro z hz
  exact_mod_cast h z hz

def blend (p x y : ℝ) := (1-p)*x + p*y

lemma between {x l r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ x = blend p l r := by
  by_cases h : l = r
  · exact ⟨0,le_rfl,zero_le_one,by unfold blend; linarith⟩
  have hpos : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
  refine ⟨(x-l)/(r-l),div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).mpr (by linarith),?_⟩
  unfold blend
  field_simp
  ring

lemma hinge {x y c p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (x ≤ c ∧ y ≤ c) ∨ (c ≤ x ∧ c ≤ y)) :
    max 0 (c - blend p x y) = blend p (max 0 (c-x)) (max 0 (c-y)) := by
  unfold blend
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h1))
      (mul_nonneg hp (sub_nonneg.mpr h2))
    rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h1))
      (mul_nonneg hp (sub_nonneg.mpr h2))
    rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

lemma affine {l : List Jump} {x y p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : clear l x y) : eval l (blend p x y) = blend p (eval l x) (eval l y) := by
  induction l with
  | nil => simp [eval,blend]
  | cons z l ih =>
    have hz := hinge hp hp' (h z (by simp))
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [eval,List.map_cons,List.sum_cons] at *
    rw [hz,ht]
    unfold blend
    ring

lemma knots : ∀ z ∈ jumps, 0 ≤ z.1 ∧ z.1 ≤ 50400 ∧ 2520 ∣ z.1 := by decide +kernel

lemma right_zero {x : ℝ} (hx : 50400 ≤ x) : W x = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have h : (z.1:ℝ) ≤ 50400 := by exact_mod_cast (knots z hz).2.1
  rw [max_eq_left (by linarith : (z.1:ℝ)-x ≤ 0),mul_zero]

lemma left_zero {x : ℝ} (hx : x ≤ 0) : W x = 0 := by
  have h (l : List Jump) (hl : ∀ z ∈ l, z ∈ jumps) :
      eval l x = (l.map fun z => (z.2:ℝ) * (z.1-x)).sum := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      have hz : 0 ≤ (z.1:ℝ) := by exact_mod_cast (knots z (hl z (by simp))).1
      specialize ih (fun i hi => hl i (by simp [hi]))
      simp only [eval,List.map_cons,List.sum_cons] at *
      rw [ih,max_eq_right (by linarith : 0 ≤ (z.1:ℝ)-x)]
  rw [W,h jumps (fun _ h => h)]
  norm_num [jumps]
  ring

-- Check each of the twenty interpolation segments directly.
lemma positive_segments : ∀ i : Fin 20,
    clearZ jumps (2520*i.val) (2520*(i.val+1)) = true ∧
    0 ≤ evalZ jumps (2520*i.val) ∧ 0 ≤ evalZ jumps (2520*(i.val+1)) := by decide +kernel

lemma nonneg (x : ℝ) : 0 ≤ W x := by
  by_cases h : x ≤ 0
  · exact (left_zero h).ge
  by_cases h' : 50400 ≤ x
  · exact (right_zero h').ge
  have ex : ∃ i : Fin 20, (↑(2520*i.val : ℤ) : ℝ) ≤ x ∧ x ≤ ↑(2520*(i.val+1) : ℤ) := by
    by_contra! hn
    have H (k : ℕ) (hk : k ≤ 20) : 2520*(k:ℝ) < x := by
      induction k with
      | zero => simp; linarith
      | succ k ih =>
        have hi := hn ⟨k,by omega⟩
        push_cast at hi ⊢
        exact hi (ih (by omega)).le
    have hh := H 20 le_rfl
    norm_num at hh
    linarith
  obtain ⟨i,h1,h2⟩ := ex
  obtain ⟨p,hp,hp',rfl⟩ := between h1 h2
  obtain ⟨hc,hl,hr⟩ := positive_segments i
  rw [W,affine hp hp' (cast_clear hc),cast_eval,cast_eval,blend]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (Int.cast_nonneg hl))
    (mul_nonneg hp (Int.cast_nonneg hr))

end Heft
