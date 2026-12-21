import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Uniform sign cubes. All dimensions are finite, with no common bound. -/
noncomputable section
open Finset Real
namespace SmallCaps

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def X (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else -1
def E (f : Cube n → ℝ) : ℝ := (∑ x, f x) / (2:ℝ)^n
def lin (a : Vec n) (x : Cube n) := ∑ i, a i * X x i
def sg (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1
def normSq (a : Vec n) := ∑ i, a i ^ 2
def coeff (f : Cube n → ℝ) (i : Fin n) := E fun x => f x * X x i
def W (f : Cube n → ℝ) := normSq (coeff f)
def moment (a : Vec n) := E fun x => |lin a x|
def cap (a : Vec n) (b : ℝ) := ∀ i, |a i| ≤ b
def unitCap (a : Vec n) (b : ℝ) := normSq a = 1 ∧ cap a b
def bounded (f : Cube n → ℝ) := ∀ x, |f x| ≤ 1
def boolean (f : Cube n → ℝ) := ∀ x, |f x| = 1
def u (k : ℕ) : ℝ := ((k - 1).choose (k / 2) : ℝ) / 2^(k - 1)
def M (k : ℕ) : ℝ := √(k:ℝ) * u k
def V (k : ℕ) := M k ^ 2
def flat (k : ℕ) (a : Vec n) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ ∀ i, |a i| = if i ∈ s then 1 / √(k:ℝ) else 0
def majority (k : ℕ) (f : Cube n → ℝ) : Prop :=
  ∃ a : Vec n, flat k a ∧ ∀ x, f x = sg (lin a x)

def walk (x : Cube n) := ∑ i, X x i
def φ (z : ℝ) := Real.exp (-(z^2)/2) / √(2 * Real.pi)
def gaussian (f : ℝ → ℝ) := ∫ z : ℝ, f z * φ z
def G (m : ℕ) (b : ℝ) :=
  E fun x : Cube m => gaussian fun z => |b * walk x + √(1 - m*b^2) * z|
/-- Conditional expectation of sign(z + Z) for standard normal Z. -/
def response (z : ℝ) := 2 * ∫ y in (0:ℝ)..z, φ y
def corr (m : ℕ) (t : ℝ) :=
  E fun x : Cube m => |walk x| * response (t * |walk x|)
def R (m : ℕ) (t : ℝ) := 2 * E fun x : Cube m => φ (t * walk x)
def slope (m : ℕ) (θ t : ℝ) := 0 < t ∧ corr m t = m * θ
def J (m : ℕ) (θ t : ℝ) := m * θ^2 + R m t ^ 2
def Kset (b : ℝ) := {v : ℝ | ∃ n, ∃ a : Vec n, unitCap a b ∧ moment a = v}
def Fset (θ : ℝ) := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ,
    boolean f ∧ cap (coeff f) θ ∧ W f = v}

theorem E_le {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem E_add (f g : Cube n → ℝ) :
    E (fun x => f x + g x) = E f + E g := by simp [E, sum_add_distrib, add_div]

theorem E_mul (c : ℝ) (f : Cube n → ℝ) :
    E (fun x => c * f x) = c * E f := by simp [E, ← mul_sum, mul_div_assoc]

theorem E_zero {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) (he : E f = 0) :
    ∀ x, f x = 0 := by
  have hz := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  exact fun x => (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hz x (mem_univ _)

theorem support_identity (a : Vec n) (f : Cube n → ℝ) :
    E (fun x => f x * lin a x) = ∑ i, a i * coeff f i := by
  simp only [E, lin, coeff, mul_sum, ← mul_div_assoc, ← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem support_le (a : Vec n) {f : Cube n → ℝ} (hf : bounded f) :
    (∑ i, a i * coeff f i) ≤ moment a := by
  rw [← support_identity]
  apply E_le
  intro x
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_left (abs_nonneg _) (hf x)))

def direction (f : Cube n → ℝ) : Vec n := fun i => coeff f i / √(W f)

theorem normalize {f : Cube n → ℝ} (hw : 0 < W f) :
    normSq (direction f) = 1 ∧ E (fun x => f x * lin (direction f) x) = √(W f) := by
  constructor
  · simp only [normSq, direction, div_pow, ← sum_div, Real.sq_sqrt hw.le]
    exact div_self hw.ne'
  · rw [support_identity]
    simp only [direction, div_mul_eq_mul_div, ← sq, ← sum_div]
    change W f / √(W f) = _
    rw [div_eq_iff (Real.sqrt_pos_of_pos hw).ne', ← sq, Real.sq_sqrt hw.le]

theorem project {f : Cube n → ℝ} (hf : bounded f) (hw : 0 < W f) :
    √(W f) ≤ moment (direction f) := by
  rw [← (normalize hw).2, support_identity]
  exact support_le _ hf

theorem active_bound (s : Finset (Fin n)) {a : Vec n} {b : ℝ} (h : cap a b) :
    ∑ i ∈ s, (a i)^2 ≤ b * ∑ i ∈ s, |a i| := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simpa [← sq] using mul_le_mul_of_nonneg_right (h i) (abs_nonneg (a i))

theorem active_cap (s : Finset (Fin n)) {a : Vec n} {b : ℝ} (h : cap a b) :
    ∑ i ∈ s, |a i| ≤ s.card * b := by
  simpa using sum_le_sum (s := s) (fun i _ => h i)

theorem active_norm (s : Finset (Fin n)) {a : Vec n} (ha : normSq a = 1) :
    (∑ i ∈ s, |a i|)^2 ≤ (s.card:ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |a i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  have aux : ∑ i ∈ s, (a i)^2 ≤ 1 := by
    rw [← ha, normSq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  exact h.trans (mul_le_of_le_one_right (by positivity) aux)

end SmallCaps
