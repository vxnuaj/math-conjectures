import EvenKhintchine.Six
import EvenKhintchine.HilbertCases

noncomputable section
namespace EK.Hilbert
open Real Finset Cube
variable {n : ℕ} {p c : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def VectorLog (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ) (c : ℝ) :=
  ∀ v : Fin n → H, unit v → entropyH v + c * deficit v ≤ entropy (flat n)

theorem log_transfer (hn : 0 < n) (hc : c ≤ 1/10)
    (h : ScalarLog n c) : VectorLog H n c := by
  intro v hv
  obtain ⟨m,M,hm⟩ := represent hn v hv
  have h1 := M.mean_mono fun j => h (M.a j) (M.unit j)
  rw [M.mean_add,M.mean_mul,M.mean_const] at h1
  rw [hm.decomposition hn hv]
  linarith only [h1,hm.log_jensen,mul_le_mul_of_nonneg_right hc M.var_nn]

theorem embed (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {a : Fin n → ℝ} (ha : energy a = 1) :
    ∃ v : Fin n → H, unit v ∧ deficit v = defect a ∧ (∀ p, momentH v p = moment a p) ∧
      entropyH v = entropy a ∧ OnLine v ∧ ∀ i, |a i| = lengths v i := by
  obtain ⟨u,hu⟩ := exists_ne (0:H)
  let z := ‖u‖⁻¹ • u
  have h0 := norm_pos_iff.mpr hu
  have hz : ‖z‖ = 1 := by
    unfold z;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h0.ne']
  let v (i) := a i • z
  have hl (i) : |a i| = lengths v i := by simp [lengths,v,norm_smul,hz]
  have hv : unit v := by simpa [unit,v,norm_smul,hz,energy] using ha
  have ho : OnLine v := ⟨z,a,hz,fun _ => rfl⟩
  have he (p) : momentH v p = moment a p := (ho.mass_eq p).trans (moment_moduli hl p).symm
  refine ⟨v,hv,?_,he,?_,ho,hl⟩
  · simp only [deficit,(rank_zero hv).mpr ho,zero_add,defect,← hl,sq_abs]
  · have hd := deriv_H v
    rw [show momentH v = moment a from funext he] at hd
    exact hd.unique (deriv_moment _)

theorem restrict_scalar [Nontrivial H] (h : VectorBound H n p c) : ScalarBound n p c := by
  intro a ha
  obtain ⟨v,hv,hd,he,_⟩ := embed H ha
  rw [← he,← hd];exact h v hv

theorem restrict_log [Nontrivial H] (h : VectorLog H n c) : ScalarLog n c := by
  intro a ha
  obtain ⟨v,hv,hd,_,he,_,_⟩ := embed H ha
  rw [← he,← hd];exact h v hv

theorem scalar_to_log (hn : 0 < n)
    (h : ∀ p, 2 < p → p < 3 → ScalarBound n p c) : ScalarLog n c := by
  intro a ha
  exact endpoint (ha.trans (flat_unit hn).symm) _ (fun p hp hu => h p hp hu a ha)

/-- Equality of the entire sets of admissible uniform coefficients, hence of their suprema. -/
theorem optimal_transfer (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] (c : ℝ) :
    (∀ n, 6 ≤ n → Even n → ∀ p, 2 < p → p < 3 → ScalarBound n p c) ↔
      (∀ n, 6 ≤ n → Even n → ∀ p, 2 < p → p < 3 → VectorBound H n p c) := by
  constructor
  · intro h n hn he p hp hu
    obtain ⟨h1,h2⟩ := six_cap (scalar_to_log (by decide) (h 6 le_rfl (by decide)))
    exact transfer (by omega) hp (by linarith) (by linarith only [h1,h2,capacity_lower hp])
      (h n hn he p hp hu)
  · exact fun h n hn he p hp hu => restrict_scalar (h n hn he p hp hu)

theorem optimal_log_transfer (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] (c : ℝ) :
    (∀ n, 6 ≤ n → Even n → ScalarLog n c) ↔
      (∀ n, 6 ≤ n → Even n → VectorLog H n c) := by
  constructor
  · intro h n hn he
    obtain ⟨h1,h2⟩ := six_cap (h 6 le_rfl (by decide))
    exact log_transfer (by omega) (by linarith only [h1,h2]) (h n hn he)
  · exact fun h n hn he => restrict_log (h n hn he)

end EK.Hilbert
