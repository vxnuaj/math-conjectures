import LinearBias
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n : ℕ} {α : Type} {B : Finset α} {p : α → ℝ} {X : α → Param n}
  {u x : Param n} {V M : Sq n}

theorem shiftedQuad (d : Draw B p X) (hu : n * len u < 1)
    (hm : M.PosSemidef) (x : Param n) :
    ∑ i ∈ B, bias p X u i * quad M (x + X i) ≤
      quad M (x - cov B p X *ᵥ u) + 2 * ∑ i ∈ B, p i * quad M (X i) := by
  have ub : (∑ i ∈ B, bias p X u i * quad M (X i)) ≤ 2 * ∑ i ∈ B, p i * quad M (X i) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dominated d hu i hi) (qnn hm _)
  have lin (z : Param n) : (∑ i ∈ B, bias p X u i * (X i ⬝ᵥ z)) = -(cov B p X *ᵥ u ⬝ᵥ z) := by
    simpa only [sum_dotProduct,smul_dotProduct,smul_eq_mul,neg_dotProduct] using
      congrArg (fun v => v ⬝ᵥ z) (correction d u)
  have step (y : Param n) : quad M (x+y) = quad M x + 2*(y ⬝ᵥ M *ᵥ x) + quad M y := by
    rw [quad,quad,quad,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
      dotSwap hm.isHermitian x y,dotProduct_comm (M *ᵥ x) y]
    ring
  have rem : quad M (x - cov B p X *ᵥ u) =
      quad M x - 2*(cov B p X *ᵥ u ⬝ᵥ M *ᵥ x) + quad M (cov B p X *ᵥ u) := by
    rw [sub_eq_add_neg,step,neg_dotProduct]
    simp only [quad,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
    ring
  rw [rem]
  simp only [step,mul_add,sum_add_distrib,mul_left_comm (bias p X u _) 2,← mul_sum,lin]
  rw [← sum_mul,(shifted d hu).norm]
  linarith only [ub,qnn hm (cov B p X *ᵥ u)]

theorem decrease (s : Strong V) (d : Draw B p X) (hu : n * len u < 1)
    (e : u = (V + cov B p X)⁻¹ *ᵥ x) :
    ∑ i ∈ B, bias p X u i * quad V⁻¹ (x + X i) ≤
      quad (V + cov B p X)⁻¹ x - quad (cov B p X) u + 2 * energy B p X V := by
  have eq : x = V *ᵥ u + cov B p X *ᵥ u := by
    rw [← add_mulVec,e,mulInv (advance s d).pos]
  refine (shiftedQuad d hu s.pos.inv.posSemidef x).trans (le_of_eq ?_)
  rw [quad,quad,quad,← e,eq,add_sub_cancel_right,invMul s.pos,add_dotProduct,
    dotProduct_comm u (cov B p X *ᵥ u),add_sub_cancel_right]
  rfl

theorem squarePos (s : Strong V) : (V⁻¹ * V⁻¹).PosSemidef := by
  have a := posSemidef_self_mul_conjTranspose V⁻¹
  rw [s.pos.inv.isHermitian.eq] at a
  exact a

theorem squareValue (s : Strong V) (x : Param n) :
    quad (V⁻¹ * V⁻¹) x = len (V⁻¹ *ᵥ x) := by
  rw [quad,← mulVec_mulVec,dotSwap s.pos.inv.isHermitian,len]

theorem driftStep (s : Strong V) (d : Draw B p X) (hu : n * len u < 1)
    (e : u = (V + cov B p X)⁻¹ *ᵥ x) :
    ∑ i ∈ B, bias p X u i * len (V⁻¹ *ᵥ (x + X i)) ≤
      len u + 2 * drift B p X V := by
  have eq : x - cov B p X *ᵥ u = V *ᵥ u := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_mulVec,e,mulInv (advance s d).pos]
  simpa only [eq,squareValue s,invMul s.pos,drift] using shiftedQuad d hu (squarePos s) x
end Mass.Bridge
