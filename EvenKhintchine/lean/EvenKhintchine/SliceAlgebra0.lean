import EvenKhintchine.SliceExpansions

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem power1_step (u v : ℕ → ℝ) (x : ℝ) :
    power1 (fun i => x^i+u i) v =
      1*x^0*power1 u v +
      1*x^1*power0 u (fun l => v (l+1)) := by
  simp only [power0,power1]
  norm_num
  ring

theorem power2_step (u v : ℕ → ℝ) (x : ℝ) :
    power2 (fun i => x^i+u i) v =
      1*x^0*power2 u v +
      2*x^1*power1 u (fun l => v (l+1)) +
      1*x^2*power0 u v := by
  simp only [power0,power1,power2]
  norm_num
  ring

theorem power3_step (u v : ℕ → ℝ) (x : ℝ) :
    power3 (fun i => x^i+u i) v =
      1*x^0*power3 u v +
      3*x^1*power2 u (fun l => v (l+1)) +
      3*x^2*power1 u v +
      1*x^3*power0 u (fun l => v (l+1)) := by
  simp only [power0,power1,power2,power3]
  norm_num
  ring

theorem power4_step (u v : ℕ → ℝ) (x : ℝ) :
    power4 (fun i => x^i+u i) v =
      1*x^0*power4 u v +
      4*x^1*power3 u (fun l => v (l+1)) +
      6*x^2*power2 u v +
      4*x^3*power1 u (fun l => v (l+1)) +
      1*x^4*power0 u v := by
  simp only [power0,power1,power2,power3,power4]
  norm_num
  ring

theorem power5_step (u v : ℕ → ℝ) (x : ℝ) :
    power5 (fun i => x^i+u i) v =
      1*x^0*power5 u v +
      5*x^1*power4 u (fun l => v (l+1)) +
      10*x^2*power3 u v +
      10*x^3*power2 u (fun l => v (l+1)) +
      5*x^4*power1 u v +
      1*x^5*power0 u (fun l => v (l+1)) := by
  simp only [power0,power1,power2,power3,power4,power5]
  norm_num
  ring

theorem power6_step (u v : ℕ → ℝ) (x : ℝ) :
    power6 (fun i => x^i+u i) v =
      1*x^0*power6 u v +
      6*x^1*power5 u (fun l => v (l+1)) +
      15*x^2*power4 u v +
      20*x^3*power3 u (fun l => v (l+1)) +
      15*x^4*power2 u v +
      6*x^5*power1 u (fun l => v (l+1)) +
      1*x^6*power0 u v := by
  simp only [power0,power1,power2,power3,power4,power5,power6]
  norm_num
  ring


end EK.Slice
