import EvenKhintchine.SliceExpansions

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem power7_step (u v : ℕ → ℝ) (x : ℝ) :
    power7 (fun i => x^i+u i) v =
      1*x^0*power7 u v +
      7*x^1*power6 u (fun l => v (l+1)) +
      21*x^2*power5 u v +
      35*x^3*power4 u (fun l => v (l+1)) +
      35*x^4*power3 u v +
      21*x^5*power2 u (fun l => v (l+1)) +
      7*x^6*power1 u v +
      1*x^7*power0 u (fun l => v (l+1)) := by
  simp only [power0,power1,power2,power3,power4,power5,power6,power7]
  norm_num
  ring

theorem power8_step (u v : ℕ → ℝ) (x : ℝ) :
    power8 (fun i => x^i+u i) v =
      1*x^0*power8 u v +
      8*x^1*power7 u (fun l => v (l+1)) +
      28*x^2*power6 u v +
      56*x^3*power5 u (fun l => v (l+1)) +
      70*x^4*power4 u v +
      56*x^5*power3 u (fun l => v (l+1)) +
      28*x^6*power2 u v +
      8*x^7*power1 u (fun l => v (l+1)) +
      1*x^8*power0 u v := by
  simp only [power0,power1,power2,power3,power4,power5,power6,power7,power8]
  norm_num
  ring


end EK.Slice
