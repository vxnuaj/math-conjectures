import LevelCapacity
/-! Keep the binomial degree factor in the coefficient estimate. -/
noncomputable section
open Finset Real
namespace Mass.Bits

/-- The least binomial mean mass among all degrees at most n. -/
def peak (n : ℕ) := mass (n/2) (n-n/2)

def factor (n : ℕ) := (peak n)⁻¹

theorem massPos (a b : ℕ) : 0 < mass a b := by
  rw [mass,← Nat.cast_add]
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (selfPowPos a)) (selfPowPos b)) (selfPowPos _)

theorem massMono (a : ℕ) : Antitone (mass a) := by
  apply antitone_nat_of_succ_le
  intro b
  have h := stepMono (show b ≤ a+b by omega)
  rw [step,step,div_le_div_iff₀ (selfPowPos b) (selfPowPos _)] at h
  have c : ((a+b+1).choose a:ℝ) * ((b:ℝ)+1) =
      ((a+b).choose a:ℝ) * ((a+b:ℕ)+1:ℝ) := by
    have s := (Nat.choose_mul_succ_eq (a+b) a).symm
    rw [show a+b+1-a = b+1 by omega] at s
    exact_mod_cast s
  rw [mass,mass,← Nat.cast_add,← Nat.cast_add,show a+(b+1) = a+b+1 by omega,
    div_le_div_iff₀ (selfPowPos _) (selfPowPos _),
    Nat.cast_add b 1,Nat.cast_add (a+b) 1,Nat.cast_one,
    pow_succ ((b:ℝ)+1),pow_succ (((a+b:ℕ):ℝ)+1)]
  calc
    _ = ((a+b+1).choose a:ℝ) * ((b:ℝ)+1) *
        ((a:ℝ)^a * (((b:ℝ)+1)^b * ((a+b:ℕ):ℝ)^(a+b))) := by ring
    _ ≤ _ := by
      rw [c]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity :
        0 ≤ (a:ℝ)^a)) (by positivity : 0 ≤ ((a+b).choose a:ℝ) * (((a+b:ℕ):ℝ)+1))).trans_eq
          (by ring)

theorem peakLe (a b : ℕ) {N : ℕ} (h : a+b ≤ N) : peak N ≤ mass a b := by
  obtain ⟨i,j,e,f,k⟩ := near a (N-a)
  rw [peak,show N/2 = i by omega,show N-i = j by omega]
  exact k.trans (massMono a (by omega))

theorem factorPos (n : ℕ) : 0 < factor n := inv_pos.mpr (massPos _ _)

theorem factorOne (n : ℕ) : 1 ≤ factor n := by
  rw [factor,one_le_inv₀ (show 0 < peak n from massPos _ _)]
  simpa [mass] using peakLe 0 0 (Nat.zero_le n)

theorem factorBound {n : ℕ} (h : 0 < n) : factor n ≤ √(2*n) := by
  have e := meanBound (n/2) (n-n/2) (by omega)
  rw [← Nat.cast_add,show n/2 + (n-n/2) = n by omega] at e
  have m : 1 ≤ (√(2*(n:ℝ))*peak n)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact e
  rw [factor,inv_le_iff_one_le_mul₀ (show 0 < peak n from massPos _ _)]
  nlinarith [mul_nonneg (sqrt_nonneg (2*(n:ℝ))) (show 0 ≤ peak n from massNN _ _)]

end Mass.Bits
