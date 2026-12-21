import SmallCaps.Window

noncomputable section
namespace SmallCaps
open Filter Real Finset Topology
variable {m : ℕ}

theorem R_positive (m : ℕ) (z : ℝ) : 0 < R m z := by
  unfold R E
  apply mul_pos (by norm_num)
  apply div_pos _ (by positivity)
  exact sum_pos (fun _ _ => φ_pos _) univ_nonempty

theorem gaussian_support (ho : Odd m) {r : ℝ} (hr : 0 < r) (b x : ℝ) :
    b * corr m x + r * R m x ≤ b * corr m (b/r) + r * R m (b/r) := by
  let F := fun y => b * corr m y + r * R m y
  have hd : ∀ z, HasDerivAt F ((b - r*z) * speed m z) z := by
    intro z
    have h := ((corr_deriv m z).const_mul b).fun_add ((R_deriv m z).const_mul r)
    convert h using 1 <;> try rfl
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hp : ∀ z, 0 ≤ speed m z := fun z => by
    rw [← (corr_deriv m z).deriv]
    exact (corr_increasing ho).monotone.deriv_nonneg
  rcases le_total x (b/r) with h|h
  · have hi : MonotoneOn F (Set.Iic (b/r)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      have he := (le_div_iff₀ hr).mp (show z ≤ b/r from Set.mem_Iic.mp (interior_subset hz))
      exact mul_nonneg (sub_nonneg.mpr (by linarith)) (hp _)
    exact hi (Set.mem_Iic.mpr h) Set.self_mem_Iic h
  · have hi : AntitoneOn F (Set.Ici (b/r)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      have he := (div_le_iff₀ hr).mp (show b/r ≤ z from Set.mem_Ici.mp (interior_subset hz))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith)) (hp _)
    exact hi Set.self_mem_Ici (Set.mem_Ici.mpr h) h

theorem mills_walk (ho : Odd m) (z : ℝ) :
    z * ((m:ℝ) * u m - corr m z) ≤ R m z := by
  have hl := (corr_limit ho).const_mul z
  have h : ∀ x, z * corr m x ≤ z * corr m z + R m z := by
    intro x
    have e := gaussian_support ho zero_lt_one z x
    rw [div_one,one_mul,one_mul] at e
    linarith only [e,R_positive m x]
  have hh := le_of_tendsto hl (Eventually.of_forall h)
  linarith only [hh]

/-- A finite perturbation estimate in the far Gaussian tail. -/
theorem shift (ho : Odd m) {b L r r₀ : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀) (hL : 0 ≤ L) (hl : 2*L ≤ b)
    (hy : r^2 ≤ r₀^2 + 2*b*L)
    (hz : max 1 large ≤ (b-L)/r) :
    let z := (b-L)/r
    r * R m z - (b-L) * (m*u m - corr m z) ≤
      b * corr m (b/r₀) + r₀ * R m (b/r₀) - b*(m*u m) + L*u m := by
  let z := (b-L)/r
  have h1 : 1 ≤ z := (max_le_iff.mp hz).1
  have hz' : 0 < z := by linarith
  have he : r*z=b-L := by unfold z; field_simp
  have hh := gaussian_support ho hr₀ b z
  have hb : r - r₀ ≤ 4*z*L := by
    rcases le_total r r₀ with h|h
    · exact (sub_nonpos.mpr h).trans (by positivity)
    apply le_of_mul_le_mul_left _ hr
    have he' : r*z*L = (b-L)*L := by rw [he]
    linarith only [hy, mul_le_mul_of_nonneg_right hl hL, he',
      mul_nonneg (sub_nonneg.mpr h) hr₀.le]
  have hi : m*u m - corr m z ≤ z*R m z := by
    apply le_of_mul_le_mul_left _ hz'
    apply (mills_walk ho z).trans
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (R_positive m z).le (by nlinarith)
  have hs := R_small ho (max_le_iff.mp hz).2
  have hu : m*u m - corr m z + 4*z*R m z ≤ u m := by
    linarith only [hs,hi,u_pos ho.pos]
  change r * R m z - (b-L) * (m*u m - corr m z) ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_right hb (R_positive m z).le,
    mul_le_mul_of_nonneg_left hu hL]


theorem cutoff_sq (ho : Odd m) :
    (m:ℝ) * (m - cutoff m ^ 2) ≤ 2 := by
  have hp := u_pos ho.pos
  have he : cutoff m * u m = 2 * M (m+2) - M m := div_mul_cancel₀ _ hp.ne'
  have hl : (m - cutoff m ^ 2) * u m ^ 2 ≤ 2 * (V m - V (m+2)) := by
    rw [sub_mul, ← V_formula m, ← mul_pow, he]
    unfold V
    linarith only [sq_nonneg (M m - M (m+2))]
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hV : V (m+2) ≤ V m :=
    (sq_le_sq₀ (M_pos (show 0 < m+2 by omega)).le (M_pos ho.pos).le).mpr (M_step ho).le
  have hh := mul_le_mul_of_nonneg_left
    (show (m:ℝ)^2 ≤ ((m:ℝ)+1)^2 by gcongr; linarith)
    (sub_nonneg.mpr hV)
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)*u m^2 by positivity)
  linarith only [V_step ho,V_formula m,hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (m:ℝ))]

/-- Geometric conversion of the block mass threshold into a Gaussian slope bound. -/
theorem far_tail {M A b r C : ℝ} (hc : 1 ≤ C) (hm : 32*C^2 ≤ M)
    (hb : 0 < b) (hA : 0 < A) (hr : 0 < r)
    (hcap : M*b^2 ≤ 1) (ha : A ≤ M*b) (hnear : M*(M-A^2) ≤ 2)
    (hy : r^2 ≤ 1 - M*b^2 + 2*b*(M*b-A)) :
    2*(M*b-A) ≤ b ∧ C ≤ (b-(M*b-A))/r := by
  have hm' : 4 ≤ M := by nlinarith
  have hm0 : 0 < M := by linarith
  have hab : A*b ≤ 1 := by linarith only [hcap,mul_le_mul_of_nonneg_right ha hb.le]
  have hL : M*(M*b-A) ≤ 2*b := by
    have h : A^2*b ≤ A := by linarith only [mul_le_mul_of_nonneg_left hab hA.le]
    linarith only [mul_le_mul_of_nonneg_right hnear hb.le,mul_le_mul_of_nonneg_left h hm0.le]
  have hl : 2*(M*b-A) ≤ b := by
    apply le_of_mul_le_mul_left _ hm0
    linarith only [hL,mul_le_mul_of_nonneg_right hm' hb.le]
  have h1 : M^2*(1-M*b^2) ≤ 2 := by
    have h := (sq_le_sq₀ hA.le (mul_pos hm0 hb).le).mpr ha
    linarith only [mul_le_mul_of_nonneg_left h hm0.le,hnear]
  have h2 : 1 ≤ 2*M*b^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm0)
    linarith only [h1,show 4 ≤ M^2 by nlinarith]
  have h3 : M*(1-M*b^2) ≤ 4*b^2 := by
    apply le_of_mul_le_mul_left _ hm0
    linarith only [h1,h2]
  have h4 : M*r^2 ≤ 8*b^2 := by
    linarith only [mul_le_mul_of_nonneg_left hy hm0.le,h3,mul_le_mul_of_nonneg_left hL hb.le]
  have h5 : 2*C*r ≤ b := by
    have hcp : 0 < C := by linarith
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2*C*r) hb.le).mp
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg r),h4]
  exact ⟨hl,(le_div_iff₀ hr).mpr (by linarith only [hl,h5])⟩

end SmallCaps
