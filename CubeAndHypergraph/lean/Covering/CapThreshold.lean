import Covering.CompressionRatio
import Covering.PairCap
import Covering.Three

/-! Choosing a smaller face below the cap. The row size grows fast
enough for the logarithmic threshold there, uniformly in q and ℓ. -/
open Real
noncomputable section
namespace Cube.Compress

variable {r d k l m q t : ℕ} {p : ℝ}

lemma exponential (hr : 64 ≤ r) (hk : r^2 ≤ k) (hq : 2 ≤ q) :
    r^2 * 8*k*(k+1)*q*(k+2)^2 ≤ q^k := by
  have h0 : 4096 ≤ k := (Nat.pow_le_pow_left hr 2).trans hk
  have kp : 0 < k := by omega
  have e : 128*8^8 ≤ k^3 := (by decide : 128*8^8 ≤ 4096^3).trans
    (Nat.pow_le_pow_left h0 _)
  have f : k^8 ≤ 8^8*2^k := (bin_lower (show 8 ≤ k by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
  have g : 64*k^5 ≤ 2^(k-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*8^8 by decide)
    calc
      _ = (128*8^8)*k^5 := by ring
      _ ≤ k^3*k^5 := Nat.mul_le_mul_right _ e
      _ = k^8 := by ring
      _ ≤ 8^8*2^k := f
      _ = _ := by rw [show 2^k = 2*2^(k-1) by rw [← pow_succ',Nat.sub_add_cancel kp]]; ring
  calc
    _ ≤ k * 8*k*(2*k)*q*(2*k)^2 := by gcongr <;> omega
    _ = q*(64*k^5) := by ring
    _ ≤ q*q^(k-1) := Nat.mul_le_mul_left _ (g.trans (Nat.pow_le_pow_left hq _))
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel kp]

lemma threshold_size (hr : 64 ≤ r) (hk : r^2 ≤ k) (hq : 2 ≤ q) (l : ℕ) :
    (r:ℝ)^2 * loss q (l+k) k * (k+2:ℝ)^2 ≤ number q (l+k) l := by
  have hp : (1:ℕ) ≤ k := by nlinarith
  have ec := exponential hr hk hq
  have ht : l+1 ≤ (l+k).choose l :=
    (Nat.choose_succ_self_right l).symm.le.trans (Nat.choose_le_choose _ (by omega))
  have hj : l+k ≤ (l+k).choose l*(k+1) := by nlinarith
  have g : r^2*8*k*((l+k)*q)*(k+2)^2 ≤ number q (l+k) l := by
    rw [number,Nat.add_sub_cancel_left]
    calc
      _ ≤ r^2*8*k*((l+k).choose l*(k+1)*q)*(k+2)^2 := by gcongr
      _ = (l+k).choose l*(r^2*8*k*(k+1)*q*(k+2)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ec
  have hqp : (0:ℝ) < ↑(l+k:ℕ)*q := by
    have : 0 < q := by omega
    have : 0 < k := by omega
    positivity
  unfold loss
  apply le_trans _ (show (r:ℝ)^2*(8*k*(↑(l+k:ℕ)*q))*(k+2:ℝ)^2 ≤ number q (l+k) l by
    rw [← mul_assoc ((r:ℝ)^2) _ _,← mul_assoc _ 8 (k:ℝ)]
    exact_mod_cast g)
  gcongr
  linarith [log_le_sub_one_of_pos hqp]

lemma first_cap (hm : 1 < p*((m:ℝ)+1)^2)
    (hp : 0 ≤ p) (hs : p*((r:ℝ)^2+1)^2 ≤ 1) :
    ∃ k : ℕ, r^2 ≤ k ∧ k < m ∧ p*((k:ℝ)+1)^2 ≤ 1 ∧
      1 < p*((k:ℝ)+2)^2 := by
  let P := fun i : ℕ => 1 < p*((i:ℝ)+1)^2
  have h : ∃ i, P i := ⟨m,hm⟩
  have hm' : Nat.find h ≤ m := Nat.find_min' h hm
  have he : r^2 < Nat.find h := by
    by_contra! he
    have a : (Nat.find h:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast he
    exact (not_lt_of_ge ((show p*((Nat.find h:ℝ)+1)^2 ≤ p*((r:ℝ)^2+1)^2 by gcongr).trans hs))
      (Nat.find_spec h)
  refine ⟨Nat.find h-1,by omega,by omega,
    le_of_not_gt (Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)),?_⟩
  have b : ((Nat.find h-1:ℕ):ℝ)+2 = (Nat.find h:ℝ)+1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  rw [b]
  exact Nat.find_spec h

end Cube.Compress
