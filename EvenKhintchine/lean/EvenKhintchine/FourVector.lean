import EvenKhintchine.FourExact
import EvenKhintchine.Capacity

noncomputable section
namespace EK.Tie
open Real Set Cube Hilbert
variable {d p : ℝ}

theorem gain_bound (hd : 0 < d) (hu : d < 1) :
    2*Pair.gain d ^ 2 ≤ d^2 * (2:ℝ)^d := by
  let x := Pair.gain d
  have he : 1+x=(2:ℝ)^d := by unfold x Pair.gain;ring
  have h := Five.rays hd hu he
  have hx := h.pos
  have h1 : x*(10+x) ≤ (7+4*x)*d := by linarith only [h.lower]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 0 ≤ x^2*(1-x)*(2+10*x-x^2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h.high.le))
      (by nlinarith [h.high])
  rw [← he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (7+4*x)^2)
  change (7+4*x)^2*(2*x^2) ≤ _
  linarith only [h3,mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+x by positivity)]

theorem exponential_gap (hd : 0 < d) (hu : d < 1) :
    d^2 * (2:ℝ)^d < d*(1+d)*(3:ℝ)^(d-1) := by
  have h1 : (1+d)/2 ≤ ((3:ℝ)/2)^(d-1) := by
    rw [rpow_def_of_pos (by norm_num)]
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonpos_right
      (log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)/2)) (sub_nonpos.mpr hu.le)]
  rw [div_rpow (by norm_num) (by norm_num),le_div_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ d*(1+d) by positivity)
  have h3 := mul_pos (mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)))
    (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (d-1))
  rw [rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at h2 h3
  linarith only [h2,h3]

theorem cap_strict (hp : 2 < p) (hu : p < 4) :
    sharpCoeff p < (p-2)*dimCap 4 p := by
  have hd : 0 < p/2-1 := by linarith
  have hv : p/2-1 < 1 := by linarith
  have hh := (gain_bound hd hv).trans_lt (exponential_gap hd hv)
  rw [show p/2-1-1=p/2-2 by ring] at hh
  rw [sharpCoeff,dimCap,show radius 4=3 by norm_num [radius]]
  linarith only [hh]

end EK.Tie

namespace EK.Hilbert
open Real Cube Tie
variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem four_exact {v : Fin 4 → H} (hv : unit v) (hp : 2 < p) (hu : p < 4) :
    momentH v p + sharpCoeff p*deficit v ≤ moment (flat 4) p ∧
      (momentH v p + sharpCoeff p*deficit v = moment (flat 4) p ↔
        OnLine v ∧ (IsFlat (lengths v) ∨ IsPair (lengths v))) := by
  obtain ⟨l,M,h⟩ := represent (by decide) v hv
  let f := fun a : Fin 4 → ℝ => moment a p + sharpCoeff p*defect a
  let d := ((p-2)*dimCap 4 p - sharpCoeff p)/2
  have hd : 0 < d := half_pos (sub_pos.mpr (cap_strict hp hu))
  have hh : momentH v p+sharpCoeff p*deficit v+d*M.variance ≤ M.mean (fun j => f (M.a j)) := by
    unfold f d
    rw [M.mean_add,M.mean_mul,h.decomposition (by decide) hv]
    linarith only [h.dim_comparison (by decide) hp hu.le]
  have hf (a) (ha : energy a=1) (he : f a=moment (flat 4) p) : EqualSupport a := by
    rcases (scalar_four a ha hp hu).2.mp he with h1|h1
    · exact support_flat (by decide) h1
    exact support_pair h1
  obtain ⟨hb,he⟩ := h.strict hv hd (f:=f) hh (fun a ha => (scalar_four a ha hp hu).1) hf
  have ht (ho : OnLine v) : momentH v p+sharpCoeff p*deficit v = f (lengths v) := by
    rw [ho.mass_eq,deficit,(rank_zero hv).mpr ho,zero_add]
  refine ⟨hb,fun hEq => ⟨he hEq,(scalar_four _ hv hp hu).2.mp ?_⟩,?_⟩
  · exact (ht (he hEq)).symm.trans hEq
  rintro ⟨ho,ht'⟩
  exact (ht ho).trans ((scalar_four _ hv hp hu).2.mpr ht')

theorem best_four (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    (hp : 2 < p) (hu : p < 4) (c : ℝ) :
    VectorBound H 4 p c ↔ (p-2)*c ≤ sharpCoeff p := by
  refine ⟨fun h => (best_scalar hp hu c).mp (restrict_scalar h),fun h v hv => ?_⟩
  linarith only [(four_exact hv hp hu).1,mul_le_mul_of_nonneg_right h (deficit_nn hv)]

end EK.Hilbert
