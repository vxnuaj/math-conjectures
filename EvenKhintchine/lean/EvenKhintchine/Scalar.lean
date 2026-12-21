import EvenKhintchine.Distance

noncomputable section
namespace EK
open MeasureTheory

/-- The even-length reduction uses the one-point bound and the chord in `s` and `t`.
For the paper's chord in `√s` and `√t`, see `EK.SqrtChord.root_pair`. -/
structure Scalar (n : ℕ) (p : ℝ) : Prop where
  single : ∀ s, 17/10 ≤ s → s ≤ (n:ℝ) → 0 ≤ cost n p (nu p) s
  pair : ∀ s t, 17/10 ≤ s → s < (n:ℝ) → (n:ℝ) < t →
    0 ≤ (t-n)*cost n p (nu p) s + (n-s)*cost n p (nu p) t +
      (t-n)*(n-s)/(t-s) * ∫ x, (wave s x - wave t x)^2 ∂nu p

/-- Both comparisons hold for real scalar arguments. Parity of the target
length is needed only later for the Fourier representation. -/
theorem scalar {n : ℕ} {p : ℝ} (hn : 6 ≤ n) (hp : 2 < p) (hq : p < 3) : Scalar n p := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c,h,hc⟩ := Minor.reserve hp hq
  have hi := constant_pos hp hq
  constructor
  · intro s hs hsn
    apply nonneg_of_mul_nonneg_right _ hi
    rw [Minor.cost_eq hp hq hn1 (by linarith)]
    exact Minor.single h hs hn' hsn
  · intro s t hs hsn hnt
    have ht : 6 ≤ t := by linarith
    let D := ∫ x, (wave s x-wave t x)^2 ∂nu p
    let w := c*(n:ℝ)^(-Minor.delta p)
    have hw : 0 < w := mul_pos h.hc (Real.rpow_pos_of_pos (by linarith) _)
    obtain ⟨hr,h1,h2⟩ := Cert.distance hp hq hn' hc h.hc hs ht
    have hf := Minor.pair hs hn' hsn hnt hr h1 h2
    have hg := Minor.two h hs hn' hsn hnt
    rw [← Minor.cost_eq hp hq hn1 (show 1 ≤ s by linarith),
        ← Minor.cost_eq hp hq hn1 (show 1 ≤ t by linarith)] at hg
    let k := (t-n)*(n-s)/(t-s)
    have hh : 0 ≤ w*((t-n)*(Minor.L s-Minor.L n)+(n-s)*(Minor.L t-Minor.L n)) +
        k*(constant p*D) := by
      have hj := mul_nonneg hw.le hf
      change 0 ≤ w*(_ + k*(constant p*D / w)) at hj
      rwa [mul_add,mul_left_comm w k,mul_div_cancel₀ _ hw.ne'] at hj
    apply nonneg_of_mul_nonneg_right _ hi
    change 0 ≤ constant p * (_ + k*D)
    unfold w at hh
    linarith only [hh,hg]
end EK
