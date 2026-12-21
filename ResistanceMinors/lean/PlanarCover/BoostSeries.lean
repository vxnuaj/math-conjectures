module
public import PlanarCover.StarExtension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! A weighted estimate on complete joins, used as a lower bound
on the energy of the unweighted graph after adding the triangles. -/
@[expose] public section
namespace Cover.Voltage.Bands
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {a b : V}
    {j : ℕ} {r : V → ℕ} {C : ℚ} {w : ℕ → ℕ}

def weight (C : ℚ) (j i : ℕ) := if i = 0 ∨ i = j then C else 1

omit [DecidableEq V] in
lemma weighted_cross (r : V → ℕ) (f : V → ℚ) (C : ℚ) (p : 0 < j) :
    ∑ i ∈ range (j+1), weight C j i * cross r f i =
      (∑ i ∈ range (j+1), cross r f i) + (C-1)*(cross r f 0+cross r f j) := by
  rw [sum_range_succ,sum_range_succ]
  have e (i) (h : i ∈ range j) :
      weight C j i * cross r f i =
        cross r f i + (if i = 0 then (C-1)*cross r f 0 else 0) := by
    rw [mem_range] at h
    by_cases l : i = 0
    · subst i; simp only [weight,if_true,true_or]; ring
    rw [if_neg l,weight,if_neg (by omega),one_mul,add_zero]
  rw [sum_congr rfl e,sum_add_distrib]
  simp only [weight,or_true,if_true,sum_ite_eq',mem_range,p]
  ring

omit [DecidableEq V] in
lemma priced_series (hi : ∀ x, r x ≤ j+1) (cp : 0 < C) (p : 0 < j)
    (sz : ∀ i, i ≤ j+1 → (part r i).card = w i) (pos : ∀ i, i ≤ j+1 → 0 < w i)
    (ha : part r 0 = {a}) (hb : part r (j+1) = {b}) (f : V → ℚ) (t : ℚ) :
    4*t*(f a - f b) ≤ E (joins r) f + 2*(C-1)*(cross r f 0+cross r f j) +
      2*t^2*∑ i ∈ range (j+1), step w i / weight C j i := by
  have h (i) (e : i ∈ range (j+1)) : 2*t*(avg r f i - avg r f (i+1)) ≤
      weight C j i * cross r f i + t^2*(step w i/weight C j i) := by
    rw [mem_range] at e
    have l := Nat.le_of_lt e
    let b := weight C j i
    have bp : 0 < b := by unfold b weight;split <;> positivity
    have u := piece r f (t/b) i (by rw [sz i l]; exact pos i l)
      (by rw [sz (i+1) e]; exact pos (i+1) e)
    have a : step (fun n => (part r n).card) i = step w i := by
      simp only [step,sz i l,sz (i+1) e]
    rw [a] at u
    have y : 2*t*(avg r f i - avg r f (i+1)) =
        b*(2*(t/b)*(avg r f i-avg r f (i+1))) := by field_simp
    rw [y]
    refine (mul_le_mul_of_nonneg_left u bp.le).trans_eq ?_
    change b*(_+_) = b*cross r f i + t^2*(step w i/b)
    field_simp
  have k := sum_le_sum h
  have z : ∑ i ∈ range (j+1), (avg r f i-avg r f (i+1)) = f a-f b := by
    have y := sum_range_sub (fun i => -avg r f i) (j+1)
    simp only [neg_sub_neg,avg,ha,hb,sum_singleton,card_singleton,Nat.cast_one,div_one] at y
    exact y
  rw [← mul_sum,z,sum_add_distrib,weighted_cross _ _ _ p,← mul_sum] at k
  rw [energy _ _ _ hi]
  linarith only [k]

def shoulders (r : V → ℕ) (j : ℕ) := part r 1 ∪ part r j

def pole (r : V → ℕ) (a b x : V) := if r x = 1 then a else b

lemma end_edges (p : 1 < j) (ha : part r 0 = {a}) (hb : part r (j+1) = {b}) :
    (∀ x ∈ shoulders r j, pole r a b x ∈ joins r x) ∧
    ∀ f : V → ℚ, ∑ x ∈ shoulders r j, (f x-f (pole r a b x))^2 =
      cross r f 0 + cross r f j := by
  have m : r a = 0 := (member ..).mp (by rw [ha];simp)
  have n : r b = j+1 := (member ..).mp (by rw [hb];simp)
  constructor
  · intro x hx
    simp only [shoulders,mem_union,member] at hx
    rw [linked,pole]
    split <;> omega
  intro f
  have l : Disjoint (part r 1) (part r j) := by
    apply disjoint_left.mpr
    simp only [member]
    intros
    omega
  simp only [shoulders,sum_union l,cross,ha,hb,sum_singleton]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [pole,if_pos ((member ..).mp hv),sub_sq_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [member] at hv
  rw [pole,if_neg (by omega)]

end Cover.Voltage.Bands
