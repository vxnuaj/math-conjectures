import Covering.TileTransfer
import Covering.Three

/-! Dense demands, including full density. Use a fixed target alphabet
of size 2¹² and free dimension floor(m/2). -/
noncomputable section
namespace Cube.Tiles
variable {m n q d l t r k : ℕ} {p : ℝ}

def cutoff (r : ℕ) := 2*(3+cutDim r 4096+27*scale r 4096^9)

lemma exponential (hk : 3 ≤ k) (hm : m ≤ 2*k+1)
    (hw : 27*scale r 4096^9 ≤ k) :
    16^m*(scale r 4096^9*k^2) ≤ 4096^k := by
  have hb := (bin_lower hk).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
  have h : scale r 4096^9*k^2 ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^3)
    apply le_trans _ hb
    rw [← mul_assoc,show k^3 = k*k^2 by ring]
    exact Nat.mul_le_mul_right _ hw
  apply (Nat.mul_le_mul_left _ h).trans
  rw [show 16 = 2^4 by decide,show 4096 = 2^12 by decide,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma many_requested (hm : cutoff r ≤ m) (hp : 1 ≤ p*16^m) :
    ((scale r 4096^9*(m/2)^2:ℕ):ℝ) ≤ p*(4096:ℝ)^(m/2) := by
  unfold cutoff at hm
  have h := exponential (by omega : 3 ≤ m/2) (by omega : m ≤ 2*(m/2)+1)
    (by omega : 27*scale r 4096^9 ≤ m/2)
  have h' : (16:ℝ)^m*↑(scale r 4096^9*(m/2)^2:ℕ) ≤ 4096^(m/2) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (16:ℝ)^m)
  rw [mul_left_comm,← mul_assoc]
  exact h'.trans (le_mul_of_one_le_left (by positivity) hp)

theorem dense [NeZero q] (hr : 64 ≤ r) (hq : 2*r*4096 ≤ q)
    (hm : cutoff r ≤ d-l) (hn : d ≤ n)
    (ht : number q d l ≤ 16^(d-l)*t) (hu : t ≤ number q d l) :
    affordable (Fin n) q d l t ((1+14*err r)*frac q d l t) := by
  have hm' := hm
  unfold cutoff at hm'
  have hd : l ≤ d := by omega
  have hN : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hd)
  have hp : 1 ≤ frac q d l t*16^(d-l) := by
    rw [frac,div_mul_eq_mul_div,le_div_iff₀ hN,one_mul,mul_comm]
    exact_mod_cast ht
  have h := large_alphabet hr (by decide) (by omega)
    (by omega : d-l ≤ n-l) hq ⟨frac_nn,frac_le hd hu⟩ (by omega) (many_requested hm hp)
  apply (h.stars_lift (l:=l) (n:=n) (d:=d)).mono _ le_rfl
  have ha := mul_le_mul_of_nonneg_right (Nat.le_ceil (frac q d l t*(q:ℝ)^(d-l)))
    (Nat.cast_nonneg (d.choose l))
  rw [frac_split' hd,mul_comm _ (d.choose l:ℝ)] at ha
  exact_mod_cast ha

end Cube.Tiles
