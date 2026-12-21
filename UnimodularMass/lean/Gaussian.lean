import Start
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open Finset MeasureTheory Real Matrix
open scoped Matrix
namespace Mass

theorem cellBound (b x : ℝ) :
    exp (-b * (x^2 + 1/12)) ≤ ∫ t in Set.Ioc (x-1/2) (x+1/2), exp (-b*t^2) := by
  let c := -b * (x^2 + 1/12)
  have hab : x-1/2 ≤ x+1/2 := by linarith
  rw [← intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ t in (x-1/2)..(x+1/2), exp c * (-b*t^2 + (1-c)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
        smul_eq_mul]
      · change exp c = _
        push_cast
        unfold c
        ring
      all_goals apply Continuous.intervalIntegrable; fun_prop
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      intro t _
      have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-b*t^2-c)) (exp_pos c).le
      rw [← exp_add, add_sub_cancel] at e
      linarith

theorem scalarGaussian (s : Finset ℤ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∑ k ∈ s, exp (-(a/2)*(((k:ℝ)+x)^2+1/12)) ≤ √(2*π) / √a := by
  let I := fun k : ℤ => Set.Ioc ((k:ℝ)+x-1/2) ((k:ℝ)+x+1/2)
  let g := fun t : ℝ => exp (-(a/2)*t^2)
  have h : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  have e : ∑ k ∈ s, ∫ t in I k, g t = ∫ t in ⋃ k ∈ s, I k, g t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have d : Disjoint (⋃ j ∈ s, I j) (I k) := by
        apply Set.disjoint_left.mpr
        intro t ht ht'
        obtain ⟨j,hj,ht⟩ := Set.mem_iUnion₂.mp ht
        have n : j ≠ k := by rintro rfl; contradiction
        rcases lt_or_gt_of_ne n with z|z
        · have z' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
          linarith [ht.2,ht'.1]
        · have z' : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
          linarith [ht.1,ht'.2]
      rw [sum_insert hk,ih,add_comm,← setIntegral_union d measurableSet_Ioc
        h.integrableOn h.integrableOn]
      simp [Set.union_comm]
  refine (sum_le_sum (s := s) (fun k _ => cellBound (a/2) ((k:ℝ)+x))).trans ?_
  change (∑ k ∈ s, ∫ t in I k, g t) ≤ _
  rw [e]
  refine (setIntegral_le_integral h (Filter.Eventually.of_forall fun _ => (exp_pos _).le)).trans ?_
  unfold g
  rw [integral_gaussian, show π / (a/2) = 2*π/a by ring,sqrt_div (by positivity)]

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def quad (M : Sq n) (x : Param n) := x ⬝ᵥ (M *ᵥ x)
def pivot (M : Sq (n+1)) := M (Fin.last n) (Fin.last n)
def edge (M : Sq (n+1)) (i : Fin n) := M (Fin.last n) i.castSucc
def schur (M : Sq (n+1)) : Sq n :=
  Matrix.of fun i j => M i.castSucc j.castSucc - edge M i * (pivot M)⁻¹ * edge M j

theorem sym {M : Sq n} (h : M.PosDef) (i j : Fin n) : M i j = M j i :=
  by simpa using h.isHermitian.apply j i

theorem pivotDet {M : Sq (n+1)} (h : M.PosDef) :
    M.det = pivot M * (schur M).det := by
  let A := M.submatrix Fin.castSucc Fin.castSucc
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => edge M i
  let D : Sq 1 := Matrix.of fun _ _ => pivot M
  have m : M.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A B Bᵀ D := by
    ext i j
    cases i <;> cases j
    · rfl
    · rename_i a b
      rw [Subsingleton.elim b 0]
      exact sym h _ _
    · rename_i a b
      rw [Subsingleton.elim a 0]; rfl
    · rename_i a b
      rw [Subsingleton.elim a 0,Subsingleton.elim b 0]; rfl
  have e : D.det = pivot M := det_fin_one D
  have d : 0 < pivot M := h.diag_pos
  letI := invertibleOfIsUnitDet D (by rw [e]; exact isUnit_iff_ne_zero.mpr d.ne')
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m := n) (n := 1)) M, m,
    det_fromBlocks₂₂,e,invOf_eq_nonsing_inv,Matrix.inv_def,adjugate_fin_one,e,Ring.inverse_eq_inv]
  congr 2
  ext i j
  simp [A,B,schur,Matrix.mul_apply,mul_comm]

theorem quadSplit {M : Sq (n+1)} (h : M.PosDef) (x : Param (n+1)) :
    quad M x = quad (schur M) (x ∘ Fin.castSucc) +
      pivot M * (x (Fin.last n) + (edge M ⬝ᵥ (x ∘ Fin.castSucc)) / pivot M)^2 := by
  let v := x ∘ Fin.castSucc
  let z := edge M ⬝ᵥ v
  have c (i : Fin n) : (M *ᵥ x) i.castSucc = (schur M *ᵥ v) i +
      edge M i * (pivot M)⁻¹ * z + edge M i * x (Fin.last n) := by
    simp only [mulVec,dotProduct,Fin.sum_univ_castSucc, schur,of_apply,
      sub_mul,sum_sub_distrib,z]
    rw [sym h i.castSucc (Fin.last n)]
    simp only [mul_sum,← mul_assoc,sub_add_cancel]
    rfl
  have last : (M *ᵥ x) (Fin.last n) = z + pivot M * x (Fin.last n) :=
    Fin.sum_univ_castSucc _
  unfold quad
  rw [dotProduct, Fin.sum_univ_castSucc,last]
  simp only [c,mul_add,sum_add_distrib]
  have e : ∑ i, x i.castSucc * edge M i = z := dotProduct_comm v (edge M)
  simp only [← mul_assoc,← sum_mul,e]
  change v ⬝ᵥ (schur M *ᵥ v) + _ + _ + _ =
    v ⬝ᵥ (schur M *ᵥ v) + pivot M * (x (Fin.last n) + z / pivot M)^2
  have d : 0 < pivot M := h.diag_pos
  field_simp
  ring

theorem schurPD {M : Sq (n+1)} (h : M.PosDef) : (schur M).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [schur,conjTranspose_apply,of_apply,star_trivial]
    rw [sym h j.castSucc i.castSucc]
    ring
  intro y hy
  let x : Param (n+1) := Fin.snoc y (-(edge M ⬝ᵥ y / pivot M))
  have e : x ∘ Fin.castSucc = y := by ext; simp [x]
  have ne : x ≠ 0 := fun h0 => hy (by rw [← e,h0]; rfl)
  have v : 0 < quad M x := by simpa [quad] using h.dotProduct_mulVec_pos ne
  rw [quadSplit h,e,show x (Fin.last n) = -(edge M ⬝ᵥ y / pivot M) by simp [x]] at v
  simpa [quad] using v

theorem schurTrace {M : Sq (n+1)} (h : M.PosDef) :
    (schur M).trace + pivot M ≤ M.trace := by
  have d : 0 < pivot M := h.diag_pos
  simp only [Matrix.trace,diag_apply,Fin.sum_univ_castSucc,schur,of_apply]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  exact sub_le_self _ (by rw [mul_right_comm]; exact mul_nonneg (mul_self_nonneg _) (by positivity))

def cell (M : Sq n) (y : Vec n) :=
  exp (-(quad M (liftV y) + M.trace / 12)/2)

theorem gridGaussian {M : Sq n} (h : M.PosDef) (s : Finset (Vec n)) :
    ∑ y ∈ s, cell M y ≤ (√(2*π))^n / √M.det := by
  induction n with
  | zero =>
    have e : ∑ y ∈ s, cell M y ≤ ∑ y, cell M y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    simpa [cell,quad,dotProduct,Fintype.sum_unique,Matrix.trace] using e
  | succ n ih =>
    let f := fun y : Vec (n+1) => y ∘ Fin.castSucc
    let g := fun y : Vec (n+1) => y (Fin.last n)
    have d : 0 < pivot M := h.diag_pos
    let K := √(2*π) / √(pivot M)
    have bound (z : Vec n) : ∑ y ∈ s with f y = z, cell M y ≤ cell (schur M) z * K := by
      let T := s.filter fun y => f y = z
      let t := (edge M ⬝ᵥ liftV z) / pivot M
      have inj : Set.InjOn g T := by
        intro x hx y hy e
        have E := ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm
        ext i
        induction i using Fin.lastCases with
        | last => exact e
        | cast i => exact congrFun E i
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (scalarGaussian (T.image g) d t)
        (show 0 ≤ cell (schur M) z from (exp_pos _).le))
      rw [mul_sum,sum_image inj]
      apply sum_le_sum
      intro y hy
      have e : liftV y ∘ Fin.castSucc = liftV z := by rw [← (mem_filter.mp hy).2]; rfl
      rw [cell,cell,← exp_add,exp_le_exp,quadSplit h,e]
      change -(_ + pivot M * ((g y : ℝ) + t)^2 + _)/2 ≤ _
      linarith [schurTrace h]
    rw [← sum_fiberwise_of_maps_to (s := s) (g := f) (t := s.image f)
      (fun y hy => mem_image_of_mem _ hy)]
    refine (sum_le_sum (fun z _ => bound z)).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (ih (schurPD h) (s.image f))
      (show 0 ≤ K by unfold K; positivity)).trans ?_
    rw [pivotDet h,sqrt_mul d.le,pow_succ]
    unfold K
    exact le_of_eq (by rw [div_mul_div_comm,mul_comm (√(schur M).det)])
end Mass
