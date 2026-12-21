import EvenKhintchine.SliceExpansions

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem power10_step (u v : ℕ → ℝ) (x : ℝ) :
    power10 (fun i => x^i+u i) v =
      1*x^0*power10 u v +
      10*x^1*power9 u (fun l => v (l+1)) +
      45*x^2*power8 u v +
      120*x^3*power7 u (fun l => v (l+1)) +
      210*x^4*power6 u v +
      252*x^5*power5 u (fun l => v (l+1)) +
      210*x^6*power4 u v +
      120*x^7*power3 u (fun l => v (l+1)) +
      45*x^8*power2 u v +
      10*x^9*power1 u (fun l => v (l+1)) +
      1*x^10*power0 u v := by
  simp only [power0,power1,power2,power3,power4,power5,power6,power7,power8,power9,power10]
  norm_num
  ring


end EK.Slice
