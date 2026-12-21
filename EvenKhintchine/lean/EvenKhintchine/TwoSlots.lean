import EvenKhintchine.CubicGain
import EvenKhintchine.Maximum
import EvenKhintchine.Odd

/-! Inserting two coefficients in vacant slots. -/
noncomputable section
namespace EK
open Real Finset Cube
variable {n : ℕ} {a : Fin n → ℝ} {i j : Fin n}

def slots (a : Fin n → ℝ) (i j : Fin n) (x y : ℝ) := move (move a i x) j y
def removeTwo (a : Fin n → ℝ) (i j : Fin n) :=
  fun k => if k=i ∨ k=j then 0 else a k

theorem remove_left (a : Fin n → ℝ) (i j : Fin n) : removeTwo a i j i = 0 := by simp [removeTwo]
theorem remove_right (a : Fin n → ℝ) (i j : Fin n) : removeTwo a i j j = 0 := by simp [removeTwo]

theorem slots_restore (a : Fin n → ℝ) (hij : i ≠ j) :
    slots (removeTwo a i j) i j (a i) (a j) = a := by
  funext k
  by_cases hi : k=i
  · subst k;simp [slots,move,removeTwo,hij]
  by_cases hj : k=j <;> simp [slots,move,removeTwo,hi,hj,hij.symm]

theorem slots_value (a : Fin n → ℝ) (i j : Fin n) (x y : ℝ) (b : Signs n) :
    value (slots a i j x y) b = value a b + x * sign (b i) + y * sign (b j) := by
  rw [slots,move_value,move_value]

theorem slots_pow (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) (x y : ℝ)
    {d : ℕ} (hd : d ≠ 0) :
    ∑ k, slots a i j x y k ^ d = (∑ k, a k ^ d) + x^d + y^d := by
  rw [slots,move_pow,move_pow]
  simp [move,hi,hj,hij.symm,hd]

theorem slots_sum (a : Fin n → ℝ) (i j : Fin n) (x y : ℝ) (f : ℝ → ℝ) (hij : i ≠ j) :
    ∑ k, f (slots a i j x y k) =
      (∑ k,f (a k)) - f (a i) - f (a j) + f (a i+x) + f (a j+y) := by
  have h (a : Fin n → ℝ) (k : Fin n) (t : ℝ) : ∑ u, f (move a k t u) =
      (∑ u, f (a u)) - f (a k) + f (a k+t) := by
    rw [← sum_erase_add _ _ (mem_univ k), ← sum_erase_add _ (fun u => f (a u)) (mem_univ k),
      add_sub_cancel_right]
    congr 1
    · exact sum_congr rfl fun _ hu => by simp [move,(mem_erase.mp hu).1]
    · simp [move]
  rw [slots,h,h]
  simp only [move,if_neg hij.symm,add_zero]
  ring

namespace Strip
open Set

theorem slot_symmetry (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) {x y x' y' : ℝ}
    (hx : |x| = |x'|) (hy : |y| = |y'|) (p : ℝ) :
    moment (slots a i j x y) p = moment (slots a i j x' y') p := by
  apply (moment_moduli (a:=slots a i j x y) (b:=fun k => |slots a i j x' y' k|)
    (fun k => ?_) p).trans (moment_moduli (fun _ => rfl) p).symm
  by_cases hk : k=i
  · subst k;simp [slots,move,hi,hij,hx]
  by_cases hl : k=j
  · subst k;simp [slots,move,hj,hij.symm,hy]
  simp [slots,move,hk,hl]

theorem pair_formula (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) (x y p : ℝ) :
    moment (slots a i j x y) p =
      avg (fun b => (sym p (value a b) (x+y) + sym p (value a b) (x-y))/2) := by
  have h1 := slot_symmetry hij hi hj (abs_neg x) (rfl : |y| = |y|) p
  have h2 := slot_symmetry hij hi hj (rfl : |x| = |x|) (abs_neg y) p
  have h3 := slot_symmetry hij hi hj (abs_neg x) (abs_neg y) p
  have h : avg (fun b => (sym p (value a b) (x+y) + sym p (value a b) (x-y))/2) =
      (moment (slots a i j x y) p + moment (slots a i j (-x) y) p +
       moment (slots a i j x (-y)) p + moment (slots a i j (-x) (-y)) p)/4 := by
    change _ = (avg (fun b => |value (slots a i j x y) b|^p) +
      avg (fun b => |value (slots a i j (-x) y) b|^p) +
      avg (fun b => |value (slots a i j x (-y)) b|^p) +
      avg (fun b => |value (slots a i j (-x) (-y)) b|^p))/4
    rw [div_eq_mul_inv,← avg_add,← avg_add,← avg_add,← avg_mul']
    apply avg_congr
    intro b
    cases h4 : b i <;> cases h5 : b j <;>
      simp only [slots_value,h4,h5,sign,sym,if_true,Bool.false_eq_true,ite_false] <;> ring_nf
  rw [h,h1,h2,h3];ring

def scaled (a : Fin n → ℝ) (r : ℝ) := fun i => a i/r

theorem sym_scale {r : ℝ} (hr : 0 < r) (p y z : ℝ) :
    sym p y z = r^p * sym p (y/r) (z/r) := by
  simp only [sym,← add_div,← sub_div,abs_div,abs_of_pos hr,div_rpow (abs_nonneg _) hr.le]
  have h : 0 < r^p := by positivity
  field_simp

theorem pair_gain (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0)
    {r : ℝ} (hr : 0 < r) (x y p : ℝ) :
    moment (slots a i j (r/2) (r/2)) p - moment (slots a i j x y) p =
      r^p / 2 * avg (fun b => gain p (value (scaled a r) b) ((x+y)/r) ((x-y)/r)) := by
  rw [pair_formula hij hi hj,pair_formula hij hi hj,← avg_sub,← avg_mul]
  apply avg_congr
  intro b
  have h1 : value (scaled a r) b = value a b / r := by
    simp only [value,scaled,div_mul_eq_mul_div,← sum_div]
  rw [h1,gain,show r/2+r/2=r by ring,sub_self,sym_scale hr p _ r,sym_scale hr p _ 0,
    sym_scale hr p _ (x+y),sym_scale hr p _ (x-y),div_self hr.ne',zero_div]
  ring
end Strip
end EK
