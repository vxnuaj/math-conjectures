import LogVolume
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n : ℕ} {V C : Sq n} {r : ℝ}

def len (x : Param n) := x ⬝ᵥ x

theorem lenSum (x : Param n) : len x = ∑ i, x i^2 := by simp [len,dotProduct,sq]

theorem lenNN (x : Param n) : 0 ≤ len x := by
  rw [lenSum]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem cauchy (x y : Param n) : (x ⬝ᵥ y)^2 ≤ len x * len y := by
  rw [lenSum,lenSum]
  exact sum_mul_sq_le_sq_mul_sq _ x y

theorem dotSwap (s : V.IsHermitian) (x y : Param n) :
    x ⬝ᵥ V *ᵥ y = V *ᵥ x ⬝ᵥ y := by
  rw [dotProduct_mulVec]
  have e : Vᵀ = V := by simpa using s.eq
  rw [← vecMul_transpose,e]

theorem mulInv (hv : V.PosDef) (x : Param n) : V *ᵥ V⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec,mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hv.det_pos.ne'),one_mulVec]

theorem invMul (hv : V.PosDef) (x : Param n) : V⁻¹ *ᵥ V *ᵥ x = x := by
  rw [mulVec_mulVec,nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv.det_pos.ne'),one_mulVec]

theorem qnn (hc : C.PosSemidef) (x : Param n) : 0 ≤ quad C x := by
  simpa [quad] using hc.dotProduct_mulVec_nonneg x

theorem inverseLen (hv : V.PosDef) (l : ∀ u, r * len u ≤ quad V u)
    (hr : 0 < r) (x : Param n) : r * quad V⁻¹ x ≤ len x := by
  let w := V⁻¹ *ᵥ x
  have nn : 0 ≤ x ⬝ᵥ w := qnn hv.inv.posSemidef x
  have a := l w
  rw [quad,show V *ᵥ w = x from mulInv hv x,dotProduct_comm] at a
  change r * (x ⬝ᵥ w) ≤ _
  rcases nn.eq_or_lt with e|p
  · rw [← e,mul_zero]; exact lenNN x
  apply le_of_mul_le_mul_right _ p
  calc
    _ = r*(x ⬝ᵥ w)^2 := by ring
    _ ≤ r*(len x*len w) := mul_le_mul_of_nonneg_left (cauchy _ _) hr.le
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a (lenNN _)

theorem resolvent (hv : V.PosDef) (hc : C.PosSemidef) (x : Param n) :
    quad V⁻¹ x - quad (V+C)⁻¹ x =
      quad V (V⁻¹ *ᵥ x - (V+C)⁻¹ *ᵥ x) + quad C ((V+C)⁻¹ *ᵥ x) := by
  let u := V⁻¹ *ᵥ x
  let v := (V+C)⁻¹ *ᵥ x
  have vu : V *ᵥ u = x := mulInv hv x
  have vv : V *ᵥ v + C *ᵥ v = x := by rw [← add_mulVec]; exact mulInv (hv.add_posSemidef hc) x
  have b : u ⬝ᵥ V *ᵥ v = x ⬝ᵥ v := by rw [dotSwap hv.isHermitian,vu]
  have c : v ⬝ᵥ V *ᵥ v + v ⬝ᵥ C *ᵥ v = v ⬝ᵥ x := by rw [← dotProduct_add,vv]
  change x ⬝ᵥ u - x ⬝ᵥ v = quad V (u-v) + quad C v
  rw [quad,quad,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,vu,b,dotProduct_comm u x]
  linarith only [c]

theorem lowerInv (hv : V.PosDef) (hc : C.PosSemidef)
    (small : ∀ y, 3*quad C y ≤ quad V y) (x : Param n) :
    3*quad C (V⁻¹ *ᵥ x) ≤ 4*(quad V⁻¹ x - quad (V+C)⁻¹ x) := by
  rw [resolvent hv hc]
  let u := V⁻¹ *ᵥ x
  let v := (V+C)⁻¹ *ᵥ x
  have a := qnn hc ((3:ℝ) • (u-v) - v)
  have b := small (u-v)
  change 3*quad C u ≤ 4*(quad V (u-v) + quad C v)
  simp only [quad,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at a b ⊢
  linarith only [a,b]
end Mass.Bridge
