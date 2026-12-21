/- Rounding the two remaining unit paths after extracting the light path. -/
import Msverify.K3.Core.NearSupply
import Msverify.K3.Independent.EightGraph

namespace Msverify.K3.Price

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

structure Counts (m h : ℤ) (D b : ℝ) (u v : A → V) (s : V) (t : Fin 3 → V)
    (x : A → ℝ) (a : A → ℤ) : Prop where
  bal : ∀ z, div u v a z = intMultiflowBalance s t ![m,h,1] z
  nn : ∀ e, 0 ≤ a e
  zero : ∀ e, x e = 0 → a e = 0
  ub : ∀ e, x e ≤ b → a e ≤ 1
  uD : ∀ e, x e ≤ D → a e ≤ m
  uDb : ∀ e, x e ≤ D + b → a e ≤ m + 1
  lD : ∀ e, D ≤ x e → m ≤ a e
  lDb : ∀ e, D + b ≤ x e → m + 1 ≤ a e
  lDD : ∀ e, 2*D ≤ x e → 2*m ≤ a e

variable {m h : ℤ} {D b : ℝ} {u v : A → V} {s : V} {t : Fin 3 → V}
  {x : A → ℝ} {a : A → ℤ}

/- After subtracting the light path, the fractional heavy counts differ
from integral demand only at the source and at the second terminal. -/
omit [Fintype V] in
private theorem Counts.cut (C : Counts m h D b u v s t x a)
    (hm : 2 ≤ m) (hl : 1 ≤ h) (hh : h < m)
    (q : DirectedPath u v s (t 2)) (S : Finset V) :
    ((∑ z ∈ S, intMultiflowBalance s (![t 0,t 1] : Fin 2 → V) (fun _ => 1) z : ℤ) : ℝ)
      < (∑ z ∈ S, div u v (fun e => (subtractPath u v a q e : ℝ) / m) z) + 1 := by
  have eq (z : V) :
      div u v (fun e => (subtractPath u v a q e : ℝ) / m) z =
        ((endpointBalance s (t 0) m z + endpointBalance s (t 1) h z : ℤ) : ℝ) / m := by
    simp [div_eq_inv_mul, div_const_mul, div_intCast, div_subtractPath, C.bal,
      intMultiflowBalance, Fin.sum_univ_three]
  have ht (z : V) :
      intMultiflowBalance s (![t 0,t 1] : Fin 2 → V) (fun _ => 1) z =
        endpointBalance s (t 0) 1 z + endpointBalance s (t 1) 1 z := by
    rw [intMultiflowBalance, Fin.sum_univ_two]
    rfl
  simp_rw [ht, eq]
  rw [← Finset.sum_div, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [sum_endpointBalance]
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hhm : (h : ℝ) < m := by exact_mod_cast hh
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hmp]
  split_ifs <;> push_cast <;> linarith

/-- The integer inequalities encode strict floor and ceiling errors. -/
private theorem strict_box {r y : ℤ} (hm : 2 ≤ m)
    (box : ⌊(r : ℝ) / m⌋ ≤ y ∧ y ≤ ⌈(r : ℝ) / m⌉) :
    (y - 1) * m < r ∧ r < (y + 1) * m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hi : (y : ℝ) ≤ ⌈(r : ℝ) / m⌉ := by exact_mod_cast box.2
  have lo : (y : ℝ) - 1 < (r : ℝ) / m := by
    linarith [Int.ceil_lt_add_one ((r : ℝ) / m)]
  exact ⟨by exact_mod_cast (lt_div_iff₀ hp).mp lo,
    by exact_mod_cast (div_lt_iff₀ hp).mp (Int.floor_le_iff.mp box.1)⟩

omit [Fintype V] [DecidableEq A] in
private theorem Counts.local_error (C : Counts m h D b u v s t x a)
    (hb : 0 < b) (hd : 2*b ≤ D) (e : A)
    (hx : 0 ≤ x e) (hu : x e ≤ 2*D)
    (y p : ℤ) (hy : y = 0 ∨ y = 1 ∨ y = 2) (hp : p = 0 ∨ p = 1)
    (pos : y ≠ 0 → 0 < x e)
    (gap : (y - 1) * m < a e - p ∧ a e - p < (y + 1) * m) :
    |D * (y : ℝ) + b * (p : ℝ) - x e| < D := by
  rw [abs_lt]
  rcases hy with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;>
    norm_num at gap ⊢
  · have hlt : x e < D := lt_of_not_ge fun h => by linarith [C.lD e h]
    constructor <;> linarith
  · have hlt : x e < D+b := lt_of_not_ge fun h => by linarith [C.lDb e h]
    constructor <;> linarith
  · have hlt : x e < 2*D := lt_of_not_ge fun h => by linarith [C.lDD e h]
    constructor <;> linarith [pos (by decide)]
  · have hgt : b < x e := lt_of_not_ge fun h => by linarith [C.ub e h]
    constructor <;> linarith
  · have hgt : D < x e := lt_of_not_ge fun h => by linarith [C.uD e h]
    constructor <;> linarith
  · have hgt : D+b < x e := lt_of_not_ge fun h => by linarith [C.uDb e h]
    constructor <;> linarith

theorem Counts.route (C : Counts m h D b u v s t x a)
    (dag : IsRankedDAG u v) (nt : ∀ i, t i ≠ s)
    (hm : 2 ≤ m) (hl : 1 ≤ h) (hh : h < m) (hb : 0 < b) (hd : 2*b ≤ D)
    (hx : ∀ e, 0 ≤ x e) (hu : ∀ e, x e ≤ 2*D) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧
      ∀ e, |routingLoad u v ![D,D,b] p e - x e| < D := by
  have ha : IntegralMultiflow u v s t ![m,h,1] a := ⟨C.nn,C.bal⟩
  have hp : ∀ i, 0 < (![m,h,1] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i <;> simp <;> omega
  obtain ⟨q,hq⟩ := exists_positive_directedPath u v dag hp nt ha 2
  let T : Fin 2 → V := ![t 0,t 1]
  let r := subtractPath u v a q
  let w := fun e => (r e : ℝ) / m
  have hr : ∀ e, 0 ≤ r e := subtractPath_nonneg u v C.nn q hq
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hw (e) : 0 ≤ w e := div_nonneg (by exact_mod_cast (hr e)) hmp.le
  obtain ⟨y,box,dy⟩ := Caps.near (tail := u) (head := v) w
    (intMultiflowBalance s T (fun _ => 1)) (intMultiflowBalance_sum _ _ _)
    (C.cut hm hl hh q)
  have yn (e) : 0 ≤ y e := (Int.floor_nonneg.mpr (hw e)).trans (box e).1
  have nT : ∀ i, T i ≠ s := by
    intro i
    fin_cases i
    · exact nt 0
    · exact nt 1
  obtain ⟨P,hP⟩ := Eight.units dag (s := s) nT (y := y) ⟨yn,dy⟩
  have hsum (e) : y e = (P 0).flow e + (P 1).flow e := by
    rw [hP, Fin.sum_univ_two]
  have zq (e) (hz : x e = 0) : q.flow e = 0 := by
    have he := hr e
    change 0 ≤ a e - q.flow e at he
    rw [C.zero e hz] at he
    linarith [q.flow_nonneg e]
  have zy (e) (hz : x e = 0) : y e = 0 := by
    have ht := (box e).2
    simp [w,r,subtractPath,C.zero e hz,zq e hz] at ht
    exact le_antisymm ht (yn e)
  have sp (i) : Omit.Supported x (P i) := by
    intro e he
    apply lt_of_le_of_ne (hx e)
    intro h
    have hz := zy e h.symm
    rw [hP] at hz
    have hone := Finset.single_le_sum (f := fun j => (P j).flow e)
      (fun j _ => (P j).flow_nonneg e) (Finset.mem_univ i)
    omega
  let p : Routing u v s t := Fin.cases (P 0) (Fin.cases (P 1)
    (Fin.cases q (fun i => Fin.elim0 i)))
  refine ⟨p,?_,fun e => ?_⟩
  · intro i
    fin_cases i
    · exact sp 0
    · exact sp 1
    · intro e he
      change q.flow e = 1 at he
      exact lt_of_le_of_ne (hx e) (fun h => by rw [zq e h.symm] at he; omega)
  have load : routingLoad u v ![D,D,b] p e =
      D * (y e : ℝ) + b * (q.flow e : ℝ) := by
    rw [routingLoad, Fin.sum_univ_three, hsum, Int.cast_add, mul_add]
    rfl
  rw [load]
  have hy : y e = 0 ∨ y e = 1 ∨ y e = 2 := by
    have h₀ := (P 0).flow_eq_zero_or_one e
    have h₁ := (P 1).flow_eq_zero_or_one e
    rw [hsum]
    omega
  exact C.local_error hb hd e (hx e) (hu e) _ _ hy (q.flow_eq_zero_or_one e)
    (fun h => lt_of_le_of_ne (hx e) (fun eq => h (zy e eq.symm)))
    (strict_box (r := r e) hm (box e))

end Msverify.K3.Price
