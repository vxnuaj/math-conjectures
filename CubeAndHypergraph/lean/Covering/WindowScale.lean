import Covering.Window

/-! A logarithmic window, uniform over all demands as soon as
sufficiently many factors force at least two image colors. -/
noncomputable section
open Finset Real
namespace Covers.Product

def hostSize (b r d : ℕ) := palette b r * (d+1)^3

def D (b r v : ℕ) := 8 * (1 + v * (log (palette b r) + 3))

def budget (b r v d : ℕ) := D b r v * (d + 1 : ℝ)^3

def shift (b r v d : ℕ) := log (D b r v) + 3 * log (d + 1)

def slack (d : ℕ) := 1 / √(d + 1 : ℝ)

lemma slack_pos (d : ℕ) : 0 < slack d := by unfold slack; positivity

lemma slack_le {d : ℕ} (hd : 3 ≤ d) : slack d ≤ 1 / 2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h : (2:ℝ) ≤ √(d + 1 : ℝ) := by
    have hn := sqrt_nonneg (d + 1 : ℝ)
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ d + 1)]
  exact one_div_le_one_div_of_le (by norm_num) h

lemma D_ge (b r v : ℕ) : 1 ≤ D b r v := by
  have h := log_nonneg (show (1:ℝ) ≤ palette b r by exact_mod_cast palette_pos b r)
  unfold D
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (by linarith : 0 ≤ log (palette b r)+3)]

lemma budget_ge (b r v d : ℕ) : (d:ℝ) + 1 ≤ budget b r v d := by
  unfold budget
  have h : (1:ℝ) ≤ d + 1 := by simp
  exact (le_self_pow₀ h (by norm_num : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (D_ge ..))

lemma budget_log (b r v d : ℕ) : log (budget b r v d) = shift b r v d := by
  unfold budget shift
  rw [log_mul (zero_lt_one.trans_le (D_ge ..)).ne' (by positivity), log_pow]
  norm_num

lemma shift_exp (b r v d : ℕ) : exp (-shift b r v d) ≤ 7*slack d := by
  have hp : 0 < budget b r v d :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < d+1) (budget_ge ..)
  have h : √(d + 1 : ℝ) ≤ d+1 := by
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ d+1), Nat.cast_nonneg (α := ℝ) d]
  rw [← budget_log, exp_neg, exp_log hp, ← one_div]
  apply (one_div_le_one_div_of_le (by positivity) (h.trans (budget_ge b r v d))).trans
  linarith [slack_pos d, show 1 / √(d + 1 : ℝ) = slack d from rfl]

lemma window_space {R d r : ℕ} (b : ℕ) (hR : R ≤ d*r) :
    (base b : ℝ)*R^2 ≤ slack d * hostSize b r d := by
  have h : (R:ℝ) ≤ (d+1)*r := by exact_mod_cast (hR.trans (Nat.mul_le_mul_right r (Nat.le_succ d)))
  have hB : (base b:ℝ)*r^2 ≤ palette b r := by
    unfold palette; push_cast; nlinarith [show (0:ℝ) ≤ base b * (r:ℝ)^2 by positivity]
  have hs : √(d+1:ℝ) ≤ d+1 := by
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ d+1), Nat.cast_nonneg (α := ℝ) d]
  unfold slack hostSize
  push_cast
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (base b:ℝ) * (((d:ℝ)+1) * r)^2 * (d+1) := by gcongr
    _ = (base b:ℝ) * r^2 * ((d:ℝ)+1)^3 := by ring
    _ ≤ _ := by gcongr

lemma window_entropy (b r v d : ℕ) :
    (d:ℝ)*v*log (hostSize b r d) - log (slack d) ≤
      slack d ^ 2 * budget b r v d / 8 := by
  let x := (d:ℝ)+1
  have hx : 1 ≤ x := by unfold x; simp
  have hp := zero_lt_one.trans_le hx
  have ht : log x ≤ x := (log_le_sub_one_of_pos hp).trans (by linarith)
  have h : 0 ≤ log (palette b r) :=
    log_nonneg (by exact_mod_cast palette_pos b r)
  have hm : log (hostSize b r d) ≤ (log (palette b r)+3)*x := by
    unfold hostSize; push_cast
    have h' : 0 < (palette b r : ℝ) := by exact_mod_cast palette_pos b r
    rw [log_mul h'.ne' (by positivity),log_pow]
    push_cast
    change log (palette b r) + 3 * log x ≤ _
    nlinarith
  have he : -log (slack d) ≤ x^2 := by
    unfold slack; rw [one_div, log_inv, neg_neg, log_sqrt (by positivity)]
    change log x / 2 ≤ _
    nlinarith
  have hh : slack d ^ 2 * budget b r v d / 8 = (1+v*(log (palette b r)+3))*x^2 := by
    unfold slack budget D
    rw [div_pow, sq_sqrt (by positivity)]
    dsimp [x]; field_simp
  rw [hh, sub_eq_add_neg, add_mul, one_mul, add_comm]
  apply add_le_add he
  calc
    _ ≤ x * (v:ℝ) * ((log (palette b r) + 3)*x) := by
      apply (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ d*v)).trans
      have : (d:ℝ) ≤ x := by unfold x; linarith
      gcongr
    _ = _ := by ring

lemma decay_of_shift {b r v d u : ℕ} (hb : 2 ≤ b)
    (h : log (2*(b:ℝ)^2) + shift b r v d ≤ Blocks.gap b * u) :
    2*(b:ℝ)^2*budget b r v d * exp (-(Blocks.gap b * u)) ≤ 1 := by
  have hp : 0 < budget b r v d :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < d+1) (budget_ge ..)
  rw [← budget_log, ← log_mul (by positivity) hp.ne'] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact (log_le_iff_le_exp (by positivity)).mp h

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

theorem uniform_window {b t R r : ℕ} (hb : 2 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (hd : 3 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    (reg : 2*b^2*t ≤ Fintype.card (∀ i, E i) ∨
      ∃ U : Finset I, (∀ i ∈ U, 2 ≤ homNumber (A i)) ∧
        log (2*(b:ℝ)^2) + shift b r (Fintype.card W) (Fintype.card I) ≤ Blocks.gap b * U.card) :
    window A R t (shift b r (Fintype.card W) (Fintype.card I)) (7*slack (Fintype.card I)) := by
  let d := Fintype.card I
  let v := Fintype.card W
  have hm : 0 < hostSize b r d := Nat.mul_pos (palette_pos b r) (by positivity)
  have hk : 1 ≤ budget b r v d := le_trans (by simp) (budget_ge ..)
  refine window_of_estimate A inj hr ht ht' (slack_pos d).le hk ?_
    (budget_log ..).le (shift_exp ..) le_rfl
  rcases reg with h|⟨U,hu,h⟩
  · exact interpolate A (by omega) bound inj hr ht h (slack_pos d) (slack_le hd) hk hm
      (window_space b hR) (window_entropy ..)
  exact interpolate_spread A hb bound inj hr ht ht' (slack_pos d) (slack_le hd) hk hm
    (window_space b hR) (window_entropy ..) U hu (decay_of_shift hb h)
end Covers.Product
