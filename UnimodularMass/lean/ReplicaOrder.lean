import ReplicaFlat
import IntrinsicCost

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} {a : Param n} {h : SupportBox p l u}

/-- The converse to stationarity for the finite exponential sum. -/
theorem tangent (v : ∀ i, ∑ x ∈ fiber A (Icc l u) b, Trunc.x (p i) (x i) * tilt p a x = 0)
    (d : Param n) : part A p l u b a ≤ part A p l u b d := by
  let R := fun x => (d-a) ⬝ᵥ (liftV x - means p)
  have z : ∑ x ∈ fiber A (Icc l u) b, R x * tilt p a x = 0 := by
    simp only [R,dotProduct,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← mul_sum]; exact mul_eq_zero_of_right _ (v i)
  unfold part
  rw [← zero_add (∑ x ∈ _, tilt p a x),← z,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have nn' : 0 ≤ tilt p a x := mul_nonneg (nn p _) (exp_pos _).le
  rw [← add_one_mul]
  refine (mul_le_mul_of_nonneg_right (add_one_le_exp (R x)) nn').trans_eq ?_
  rw [tilt,tilt,mul_left_comm,← exp_add]
  dsimp only [R]
  rw [← add_dotProduct,sub_add_cancel]

theorem copyMin (m : MinTilt h A b k a) (d : Param (n*k)) :
    part (rep k A) (copy k p) (copy k l) (copy k u) (k • b) (copy k a) ≤
    part (rep k A) (copy k p) (copy k l) (copy k u) (k • b) d := by
  refine tangent (fun z => ?_) d
  rw [flatSum]
  simp only [copyTilt]
  exact centered m (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

theorem copyPart (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n) :
    part (rep k A) (copy k p) (copy k l) (copy k u) (k • b) (copy k a) = Z h A b k a := by
  rw [part,flatSum]
  simp only [copyTilt,norm h]

theorem order (tu : A.IsTotallyUnimodular) (hb : Central A p b) (m : MinTilt h A b k a)
    (i : Fin n) (j : Fin k) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∑ x ∈ pool A k l u b, g (x i j) * (weight p a x / Z h A b k a) ≤
      ∑ z ∈ Icc (l i) (u i), g z * (p i).p z := by
  have e := (copySupport h k).tiltOrder (A := rep k A) (tu.submatrix _ _) (copyCentral hb k)
    (copyMin m) (finProdFinEquiv (i,j)) hg
  rw [flatSum,copyPart h] at e
  simpa only [copyTilt,copy,flat,Equiv.symm_apply_apply] using e

theorem second (tu : A.IsTotallyUnimodular) (hb : Central A p b) (m : MinTilt h A b k a)
    (i : Fin n) (j : Fin k) :
    av A p l u b a (fun x : Sheet n k => Trunc.x (p i) (x i j)^2) ≤
      (p i).variance * Z h A b k a := by
  have e := order tu hb m i j (centeredSquare (p i).mean)
  have v := (Trunc.varianceSum (p i)).tsum_eq
  rw [tsum_eq_sum (s := Icc (l i) (u i)) (fun z hz => by simp [Trunc.m2,h.outside i z hz])] at v
  simp only [← mul_div_assoc,← sum_div] at e
  rw [← v]
  exact (div_le_iff₀ (pos h tu hb k a)).mp e

end Mass.Replicas
