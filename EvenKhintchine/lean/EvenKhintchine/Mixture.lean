import EvenKhintchine.Multiplier
import EvenKhintchine.Curvature

noncomputable section
namespace EK.Cube
open Finset Real

/-- A convex decomposition of a positive semidefinite quadratic form of trace one. -/
structure Mixture (n : ℕ) (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  a : ι → Fin n → ℝ
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  unit : ∀ j, energy (a j) = 1

namespace Mixture
variable {n : ℕ} {ι : Type*} [Fintype ι] (M : Mixture n ι)

def z (s : Signs n) := ∑ j, M.w j*value (M.a j) s^2
def dev (j : ι) (s : Signs n) := value (M.a j) s^2 - M.z s
def variance := ∑ j, M.w j * avg (fun s => M.dev j s ^ 2)
def mass (p : ℝ) := avg (fun s => M.z s ^ (p/2))

theorem z_nn (s : Signs n) : 0 ≤ M.z s :=
  sum_nonneg fun i _ => mul_nonneg (M.nn i) (sq_nonneg _)

theorem z_avg : avg M.z = 1 := by
  unfold z
  simp only [avg_sum,avg_mul,avg_sq,M.unit,mul_one,M.total]

theorem var_nn : 0 ≤ M.variance :=
  sum_nonneg fun i _ => mul_nonneg (M.nn i) (avg_nn fun _ => sq_nonneg _)

theorem dev_poly (j : ι) : Quadratic (M.dev j) := by
  have h := (square_centered (M.a j)).sub (Quadratic.sum
    (fun i s => M.w i * (value (M.a i) s^2 - energy (M.a i)))
    (fun i => (square_centered (M.a i)).mul (M.w i)) univ)
  unfold dev z
  simpa only [mul_sub,sum_sub_distrib,M.unit,mul_one,M.total,
    sub_sub_sub_cancel_right] using h

def ProductBound (n : ℕ) (R : ℝ) :=
  ∀ {Y : Signs n → ℝ}, Quadratic Y → ∀ a, avg (fun s => Y s^2 * value a s^2) ≤
    R*avg (fun s => Y s^2) * energy a

variable {R : ℝ}

theorem weighted (hb : ProductBound n R) (j : ι) :
    avg (fun s => M.dev j s ^ 2 * M.z s) ≤ R*avg (fun s => M.dev j s ^ 2) := by
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (hb (M.dev_poly j) (M.a i)) (M.nn i)
  simp only [M.unit,mul_one,← sum_mul,M.total,one_mul] at h
  refine le_trans (le_of_eq ?_) h
  simp only [← avg_mul,← avg_sum]
  apply avg_congr
  intro s
  rw [z,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def linearTerm (r : ℝ) (j : ι) (s : Signs n) := r * M.z s^(r-1) * M.dev j s

theorem linear_cancel (r : ℝ) : (∑ j, M.w j * avg (M.linearTerm r j)) = 0 := by
  simp only [← avg_mul,← avg_sum]
  rw [← avg_const (n:=n) 0]
  apply avg_congr
  intro s
  have h : ∑ j, M.w j * M.dev j s = 0 := by
    simp only [dev,mul_sub,sum_sub_distrib,← sum_mul,M.total,one_mul,z,sub_self]
  simp only [linearTerm,mul_left_comm (M.w _) (r * _),← mul_sum,h,mul_zero]

theorem remainder (hR : 0 < R) (hb : ProductBound n R) (j : ι) {r : ℝ} (hr : 1 < r) (hu : r ≤ 2) :
    M.mass (2*r) + avg (M.linearTerm r j) + curvature R r * avg (fun s => M.dev j s ^ 2)
      ≤ moment (M.a j) (2*r) := by
  let y := fun s => M.dev j s ^ 2
  let x := fun s => value (M.a j) s ^ 2
  have h0 : 0 ≤ correction R r := by exact div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have h1 := hb (M.dev_poly j) (M.a j)
  rw [M.unit,mul_one] at h1
  have h2 := M.weighted hb j
  have h3 : 0 ≤ 3*R * avg y - avg (fun s => y s*x s) - 2*avg (fun s => y s*M.z s) := by
    unfold y x;linarith only [h1,h2]
  have h := avg_mono fun s => power_remainder hR hr hu (sq_nonneg (value (M.a j) s)) (M.z_nn s)
  simp only [avg_add,avg_mul,avg_sub] at h
  rw [← avg_pow,mass,show 2*r/2 = r by ring]
  unfold linearTerm dev
  unfold y x dev at h3
  linarith only [h,mul_nonneg (curvature_pos hR hr).le (mul_nonneg h0 h3)]

/-- Quantitative Jensen inequality on the cone of quadratic forms. -/
theorem jensen (hR : 0 < R) (hb : ProductBound n R) {p : ℝ} (hp : 2 < p) (hu : p ≤ 4) :
    M.mass p + curvature R (p/2) * M.variance ≤ ∑ j, M.w j*moment (M.a j) p := by
  have h := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left
    (M.remainder hR hb j (r:=p/2) (by linarith) (by linarith)) (M.nn j)
  simp only [show 2*(p/2)=p by ring,mul_add,sum_add_distrib,← sum_mul,M.total,one_mul,
    M.linear_cancel,add_zero] at h
  unfold variance
  simpa only [mul_sum,mul_left_comm (curvature R (p/2)) (M.w _)] using h

theorem var_formula :
    M.variance = (∑ j, M.w j * avg (fun s => value (M.a j) s ^ 4)) -
      avg (fun s => M.z s ^ 2) := by
  unfold variance
  simp only [← avg_mul,← avg_sum,← avg_sub]
  apply avg_congr
  intro s
  have h (j : ι) : M.w j * M.dev j s ^ 2 =
      M.w j * value (M.a j) s ^ 4 - 2*(M.w j*value (M.a j) s^2)*M.z s +
        M.w j*M.z s^2 := by unfold dev;ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,M.total,one_mul,z]
  ring

end Mixture
end EK.Cube
