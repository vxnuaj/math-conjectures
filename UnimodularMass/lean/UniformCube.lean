import DimensionLocal
import OneDim
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Cube

def prob (m : ℕ) (z : ℤ) := if z ∈ Icc (-(m:ℤ)) m then (2*(m:ℝ)+1)⁻¹ else 0

theorem series (m : ℕ) (f : ℤ → ℝ) :
    HasSum (fun z => f z * prob m z) ((∑ z ∈ Icc (-(m:ℤ)) m, f z) / (2*m+1:ℝ)) := by
  rw [div_eq_mul_inv,sum_mul]
  have h : (∑ z ∈ Icc (-(m:ℤ)) m, f z * prob m z) =
      ∑ z ∈ Icc (-(m:ℤ)) m, f z * (2*(m:ℝ)+1)⁻¹ := by
    exact sum_congr rfl (fun z hz => by rw [prob,if_pos hz])
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun z e => by simp [prob,e]

theorem step (m : ℕ) (f : ℤ → ℝ) :
    ∑ z ∈ Icc (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ), f z =
      f (m+1) + (f (-(m+1)) + ∑ z ∈ Icc (-(m:ℤ)) m, f z) := by
  push_cast
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : -((m:ℤ)+1) ≤ m+1),
    sum_insert (by simp),← insert_Icc_add_one_left_eq_Icc
      (by omega : -((m:ℤ)+1) ≤ m),sum_insert (by simp)]
  simp

theorem moments (m : ℕ) :
    (∑ z ∈ Icc (-(m:ℤ)) m, (z:ℝ)) = 0 ∧
    (∑ z ∈ Icc (-(m:ℤ)) m, (z:ℝ)^2) = m*(m+1)*(2*m+1)/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [step,step m (fun z => (z:ℝ)^2),ih.1,ih.2]
    push_cast
    constructor <;> ring

def law (m : ℕ) : Law where
  p := prob m
  nonneg k := by unfold prob; split <;> positivity
  prob := by
    have h := series m (fun _ => 1)
    have card : (Icc (-(m:ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc]; omega
    rw [sum_const,card,nsmul_eq_mul,mul_one] at h
    push_cast at h
    simpa [show (2*m+1:ℝ) ≠ 0 by positivity] using h
  interval i j k a b c d := by
    have inc (z : ℤ) (h : 0 < prob m z) : z ∈ Icc (-(m:ℤ)) m := by
      by_contra e
      simp [prob,e] at h
    rw [prob,if_pos (mem_Icc.mpr
      ⟨(mem_Icc.mp (inc _ c)).1.trans a,b.trans (mem_Icc.mp (inc _ d)).2⟩)]
    positivity
  lc i := by
    by_cases h : i-1 ∈ Icc (-(m:ℤ)) m
    · by_cases g : i+1 ∈ Icc (-(m:ℤ)) m
      · have e : i ∈ Icc (-(m:ℤ)) m := by simp only [mem_Icc] at *; omega
        simp only [prob,h,g,e,if_true,sq,le_refl]
      rw [show prob m (i+1) = 0 from if_neg g,mul_zero]
      exact sq_nonneg _
    rw [show prob m (i-1) = 0 from if_neg h,zero_mul]
    exact sq_nonneg _
  second := (series m (fun z => (z:ℝ)^2)).summable

theorem mean (m : ℕ) : (law m).mean = 0 := by
  have h := (series m (fun z => (z:ℝ))).tsum_eq
  rwa [(moments m).1,zero_div] at h

theorem variance (m : ℕ) : (law m).variance = m*(m+1)/3 := by
  rw [Law.variance,mean]
  simp only [sub_zero]
  have h := (series m (fun z => (z:ℝ)^2)).tsum_eq
  rw [(moments m).2] at h
  exact h.trans (by field_simp)

theorem normalized (r m : ℕ) :
    let A : Mat r r := 1
    let p : Fin r → Law := fun _ => law m
    Central A p 0 ∧ (∀ i, (p i).variance = m*(m+1)/3) ∧
    √(S A p).det * mass A p 0 = (12:ℝ) ^ (-(r:ℝ)/2) := by
  dsimp only
  refine ⟨by simp [Central,liftOne,mean],fun _ => variance m,?_⟩
  have k : √((law m).variance+1/12) * (law m).p 0 = (√12)⁻¹ := by
    have e : (law m).variance+1/12 = (2*m+1:ℝ)^2/12 := by rw [variance]; ring
    have p0 : (law m).p 0 = (2*(m:ℝ)+1)⁻¹ := by simp [law,prob]
    rw [e,p0,sqrt_div (sq_nonneg _),sqrt_sq (by positivity)]
    field_simp
  rw [identityDet,identityMass,joint,← prod_mul_distrib]
  simp only [Pi.zero_apply,k,prod_const,card_univ,Fintype.card_fin]
  rw [show -(r:ℝ)/2 = -(1/2:ℝ)*r by ring,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_neg (by norm_num),sqrt_eq_rpow]

end Mass.Examples.Cube
