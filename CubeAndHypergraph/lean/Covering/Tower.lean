import Covering.Iterated

/-! The precise tower range with a threshold independent of q. -/
noncomputable section
open Filter Real Topology
namespace Cube.Compress
variable {q d : ℕ}

def tower : ℕ → ℕ → ℕ
  | 0, d => d
  | i+1, d => tower i (2^d-1)

lemma digits_iff (hq : 2 ≤ q) : digits q ≤ d ↔ q ≤ 2^d-1 := by
  have h := Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (x := d) (y := q) (by omega)
  have he : 0 < (2:ℕ)^d := by positivity
  unfold digits
  omega

theorem tower_iff (hq : 2 ≤ q) (j : ℕ) : step j q ≤ d ↔ q ≤ tower (j+1) d := by
  induction j generalizing d with
  | zero => exact digits_iff hq
  | succ j ih =>
    rw [step,digits_iff (step_ge hq j),ih]; rfl

theorem tower_limit (q n d l t j : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ 2*(j i+1) ≤ l i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i) ∧ q i ≤ tower (j i+1) (d i))
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/(↑(d i-l i:ℕ)*log (d i))) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  apply iterated q n d l t j _ hd
  · rw [tendsto_atTop]
    intro b
    filter_upwards [h,ht.eventually_ge_atTop (2*max b 0)] with i hi hw
    obtain ⟨hq,hj,hl,_,_,_,hq'⟩ := hi
    have ds : 1 < (d i:ℝ) := by exact_mod_cast (show 1 < d i by omega)
    have dp : 0 < (d i:ℝ) := by linarith
    have mp : 0 < (↑(d i-l i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have zp : 0 < step (j i) (q i) := by have := step_ge hq (j i); omega
    have hp := loss_pos (show 2 ≤ d i by omega) zp (show 0 < d i-l i by omega)
    have hdlog := log_pos ds
    unfold loss at hp
    have he : log ((d i:ℝ)*step (j i) (q i)) ≤ 2*log (d i) := by
      have h' : (d i:ℝ)*step (j i) (q i) ≤ (d i:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((tower_iff hq _).mpr hq')) dp.le
      have e := log_le_log (by positivity) h'
      rw [log_pow] at e
      norm_num at e
      exact e
    rw [le_div_iff₀ (by positivity)] at hw
    apply (le_max_left b 0).trans
    rw [le_div_iff₀ (by linarith)]
    apply le_trans _ hw
    calc
      _ ≤ max b 0*(↑(d i-l i:ℕ)*(2*log (d i))) := by gcongr
      _ = _ := by ring
  filter_upwards [h] with i hi
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1⟩

end Cube.Compress
