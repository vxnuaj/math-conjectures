import EvenKhintchine.Mixture
import EvenKhintchine.Two
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace EK
open Finset Real Cube

namespace Cube.Mixture
variable {n : ℕ} {ι : Type*} [Fintype ι] (M : Mixture n ι)

def gram (i j : Fin n) := ∑ k, M.w k * (M.a k i * M.a k j)

theorem gram_form (s : Signs n) :
    M.z s = ∑ i, ∑ j, sign (s i) * sign (s j) * M.gram i j := by
  simp only [z,value,sq,gram,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Cube.Mixture

namespace Hilbert
variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def sample (v : Fin n → H) (s : Signs n) := ∑ i, sign (s i) • v i
def momentH (v : Fin n → H) (p : ℝ) := avg (fun s => ‖sample v s‖ ^ p)
def entropyH (v : Fin n → H) := avg (fun s => ‖sample v s‖^2 * log ‖sample v s‖)
def lengths (v : Fin n → H) := fun i => ‖v i‖
def unit (v : Fin n → H) := ∑ i, ‖v i‖^2 = 1
def rankLoss (v : Fin n → H) := 1 - ∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2
def deficit (v : Fin n → H) := rankLoss v + defect (lengths v)

def Rel (v : Fin n → H) (M : Mixture n (Fin m)) := ∀ i j,
  M.gram i j = inner ℝ (v i) (v j)

private theorem factors (v : Fin n → H) :
    ∃ m : ℕ, ∃ F : Fin m → Fin n → ℝ, ∀ i j,
      ∑ k, F k i * F k j = inner ℝ (v i) (v j) := by
  let S := Submodule.span ℝ (Set.range v)
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let u (i) : S := ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  let b := stdOrthonormalBasis ℝ S
  refine ⟨_,fun k i => inner ℝ (u i) (b k),fun i j => ?_⟩
  refine Eq.trans ?_ (b.sum_inner_mul_inner (u i) (u j))
  exact sum_congr rfl fun k _ => by dsimp only;rw [real_inner_comm (b k) (u j)]

theorem represent (hn : 0 < n) (v : Fin n → H) (hv : unit v) :
    ∃ m : ℕ, ∃ M : Mixture n (Fin m), Rel v M := by
  obtain ⟨m,F,hF⟩ := factors v
  let w := fun k => energy (F k)
  have hw (k) : 0 ≤ w k := energy_nn _
  have ht : (∑ k, w k) = 1 := by
    unfold w energy
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (show ∑ i, ‖v i‖^2 = 1 from hv)
    simpa only [sq,real_inner_self_eq_norm_sq] using hF i i
  let a := fun k i => if w k = 0 then flat n i else F k i / √(w k)
  have he (k) : energy (a k) = 1 := by
    by_cases h : w k = 0
    · simpa [a,h,energy] using flat_unit hn
    simp only [energy,a,if_neg h,div_pow,sq_sqrt (hw k),← sum_div]
    exact div_self h
  refine ⟨m,⟨w,a,hw,ht,he⟩,fun i j => ?_⟩
  rw [← hF]
  refine sum_congr rfl fun k _ => ?_
  change w k * (a k i * a k j) = _
  by_cases h : w k = 0
  · have hi := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => sq_nonneg (F k i))).mp
      h i (mem_univ i)
    simp [sq_eq_zero_iff.mp hi,h]
  · simp only [a,if_neg h,div_mul_div_comm,← sq,sq_sqrt (hw k)]
    field_simp

variable {v : Fin n → H} {M : Mixture n (Fin m)}

theorem Rel.diag (h : Rel v M) (i : Fin n) : M.gram i i = ‖v i‖^2 :=
  (h i i).trans (real_inner_self_eq_norm_sq _)

theorem Rel.form (h : Rel v M) (s : Signs n) : M.z s = ‖sample v s‖^2 := by
  rw [M.gram_form,← real_inner_self_eq_norm_sq]
  simp only [sample,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j,real_inner_comm (v i) (v j)];ring

theorem Rel.mass_eq (h : Rel v M) (p : ℝ) : M.mass p = momentH v p := by
  apply avg_congr
  intro s
  rw [h.form,← rpow_natCast_mul (norm_nonneg _)]
  norm_num;ring_nf

theorem Rel.second (h : Rel v M) : momentH v 2 = 1 := by
  rw [← h.mass_eq,Mixture.mass]
  norm_num [M.z_avg]

theorem Rel.fourth (h : Rel v M) : momentH v 4 = avg (fun s => M.z s ^ 2) := by
  rw [← h.mass_eq,Mixture.mass]
  norm_num [show (4:ℝ)/2 = 2 by norm_num,rpow_two]

end Hilbert
end EK
