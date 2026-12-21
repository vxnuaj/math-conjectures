import EvenKhintchine.SliceExpansions

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem power9_step (u v : ℕ → ℝ) (x : ℝ) :
    power9 (fun i => x^i+u i) v =
      1*x^0*power9 u v +
      9*x^1*power8 u (fun l => v (l+1)) +
      36*x^2*power7 u v +
      84*x^3*power6 u (fun l => v (l+1)) +
      126*x^4*power5 u v +
      126*x^5*power4 u (fun l => v (l+1)) +
      84*x^6*power3 u v +
      36*x^7*power2 u (fun l => v (l+1)) +
      9*x^8*power1 u v +
      1*x^9*power0 u (fun l => v (l+1)) := by
  simp only [power0,power1,power2,power3,power4,power5,power6,power7,power8,power9]
  norm_num
  ring


end EK.Slice
