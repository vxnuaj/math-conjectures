import EvenKhintchine.Gram
import EvenKhintchine.Regions

noncomputable section
namespace EK.Cube
open Finset Real
variable {n m : ℕ}

def angleLoss (a b : Fin n → ℝ) := 1 - pairing a b ^ 2

theorem angle_nn {a b : Fin n → ℝ} (ha : energy a = 1) (hb : energy b = 1) :
    0 ≤ angleLoss a b := by
  rw [angleLoss,sub_nonneg]
  simpa only [ha,hb,one_mul] using (mixed_bound a b).2

namespace Mixture
variable (M : Mixture n (Fin m))

def mean (f : Fin m → ℝ) := ∑ j, M.w j*f j

theorem mean_const (x : ℝ) : M.mean (fun _ => x) = x := by
  rw [mean,← sum_mul,M.total,one_mul]

theorem mean_mono {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) : M.mean f ≤ M.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (M.nn i)

theorem mean_nn {f : Fin m → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ M.mean f :=
  (M.mean_const 0).symm.le.trans (M.mean_mono h)

theorem mean_add (f g : Fin m → ℝ) :
    M.mean (fun j => f j + g j) = M.mean f + M.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_sub (f g : Fin m → ℝ) :
    M.mean (fun j => f j - g j) = M.mean f - M.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_mul (c : ℝ) (f : Fin m → ℝ) :
    M.mean (fun j => c * f j) = c*M.mean f := by
  simp only [mean,mul_sum,mul_left_comm (M.w _) c]

theorem mean_mul' (c : ℝ) (f : Fin m → ℝ) :
    M.mean (fun j => f j*c) = M.mean f*c := by
  simp only [mean,sum_mul,mul_assoc]

theorem mean_sum {ι : Type*} [Fintype ι] (f : ι → Fin m → ℝ) :
    M.mean (fun j => ∑ i, f i j) = ∑ i, M.mean (f i) := by
  simp only [mean,mul_sum];rw [sum_comm]

theorem mean_avg (f : Fin m → Signs n → ℝ) :
    M.mean (fun j => avg (f j)) = avg (fun s => M.mean (fun j => f j s)) := by
  simp only [mean,avg_sum,avg_mul]

theorem mean_gram (i j : Fin n) :
    M.mean (fun k => M.a k i * M.a k j) = M.gram i j := rfl

theorem mean_diag (i : Fin n) :
    M.mean (fun k => M.a k i ^ 2) = M.gram i i := by rw [← M.mean_gram];simp [sq]

theorem mean_z (s : Signs n) : M.mean (fun k => value (M.a k) s ^ 2) = M.z s := rfl

theorem mean_angle : M.mean (fun j => M.mean (fun k => angleLoss (M.a j) (M.a k))) =
    1 - ∑ i, ∑ l, M.gram i l ^ 2 := by
  have h (a b : Fin n → ℝ) : pairing a b ^ 2 =
      ∑ i, ∑ l, (a i*a l)*(b i*b l) := by
    rw [pairing,sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum];exact sum_congr rfl fun l _ => by ring
  simp only [angleLoss,h,M.mean_sub,M.mean_const,M.mean_sum,M.mean_mul,M.mean_gram,
    M.mean_mul',sq]

theorem mean_squares :
    M.mean (fun j => M.mean (fun k => ∑ i, M.a j i^2 * M.a k i^2)) =
      ∑ i, M.gram i i ^ 2 := by
  simp only [M.mean_sum,M.mean_mul,M.mean_diag,M.mean_mul']
  simp [sq]

theorem z_sq :
    avg (fun s => M.z s ^ 2) = 1 + 2*(∑ i, ∑ l, M.gram i l^2) - 2*(∑ i, M.gram i i^2) := by
  have h (j k : Fin m) : avg (fun s => value (M.a j) s^2*value (M.a k) s^2) =
      1 + 2*(1-angleLoss (M.a j) (M.a k)) - 2*∑ i,M.a j i^2*M.a k i^2 := by
    rw [mixed_fourth,M.unit,M.unit,angleLoss];ring
  have hh := congrArg (fun f => M.mean fun j => M.mean (f j))
    (show (fun j k => avg (fun s => value (M.a j) s^2*value (M.a k) s^2)) =
        fun j k => 1 + 2*(1-angleLoss (M.a j) (M.a k)) - 2*∑ i,M.a j i^2*M.a k i^2 from
      funext fun j => funext fun k => h j k)
  simp only [M.mean_avg,M.mean_mul,M.mean_mul',M.mean_z,M.mean_add,M.mean_sub,M.mean_const,
    M.mean_angle,M.mean_squares,sub_sub_cancel] at hh
  simpa only [sq] using hh

theorem spread : M.variance = 2*(1-∑ i, ∑ l, M.gram i l^2) -
    M.mean (fun j => M.mean (fun k => ∑ i, (M.a j i^2-M.a k i^2)^2)) := by
  have h (j k : Fin m) : (∑ i, (M.a j i^2-M.a k i^2)^2) =
      (∑ i,M.a j i^4) - 2*(∑ i,M.a j i^2*M.a k i^2) + ∑ i,M.a k i^4 := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib];exact sum_congr rfl fun i _ => by ring
  rw [M.var_formula,M.z_sq]
  change M.mean (fun j => avg (fun s => value (M.a j) s ^ 4)) - _ = _
  simp only [h,avg_fourth,M.unit,M.mean_sub,M.mean_const,M.mean_add,M.mean_mul,M.mean_squares]
  ring
end Mixture
end EK.Cube
