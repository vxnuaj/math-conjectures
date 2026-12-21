import Covering.Sandwich

/-! Uniform estimates with explicit constants for all demands. -/
open Finset Real Filter Topology
namespace Covers.Product
noncomputable section
open Classical Lower

def palette (b r : ℕ) := 2*(base b * r^2 + 1)

def overhead (b r v : ℕ) : ℝ :=
  32*(2 + v * (2 * log (palette b r) + 2))

def scale (b r v d : ℕ) : ℝ := overhead b r v * d * log (d+1)

def price (b : ℕ) : ℝ := 5+2*(b:ℝ)^2

lemma half_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by positivity)
  rw [log_inv] at h
  linarith

lemma palette_pos (b r : ℕ) : 0 < palette b r := by unfold palette; positivity

lemma overhead_pos (b r v : ℕ) : 0 < overhead b r v := by
  have h : (1:ℝ) ≤ palette b r := by exact_mod_cast palette_pos b r
  have := log_nonneg h
  unfold overhead
  positivity

lemma bound_palette {d R r : ℕ} (b : ℕ) (hr : R ≤ d*r) :
    palette b R ≤ palette b r * (d+1)^2 := by
  unfold palette
  rw [mul_assoc]
  have he : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (by omega)
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul]
  apply Nat.add_le_add _ he
  rw [mul_assoc, ← mul_pow]
  have h : R ≤ r*(d+1) := hr.trans (by rw [mul_add,mul_one,mul_comm r]; omega)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma scale_budget {d R r : ℕ} (b v : ℕ) (hd : 1 ≤ d) (hr : R ≤ d*r) :
    1 ≤ scale b r v d ∧
    (d:ℝ)*v*log (palette b R) - log (1/2) ≤ ((1:ℝ)/2)^2*scale b r v d/8 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1:ℝ)/2 ≤ log (d+1) :=
    half_log_two.trans (log_le_log (by norm_num) (by linarith))
  have h0 : 0 ≤ log (palette b r) := log_nonneg (by exact_mod_cast palette_pos b r)
  have hh : 1 ≤ 2*d*log ((d:ℝ)+1) := by nlinarith
  have l : log (palette b R) ≤ (2*log (palette b r)+2)*log (d+1) := by
    have le : (palette b R:ℝ) ≤ palette b r * ((d:ℝ)+1)^2 := by
      exact_mod_cast bound_palette b hr
    have hR : (0:ℝ) < palette b R := by exact_mod_cast palette_pos b R
    have hp : (0:ℝ) < palette b r := by exact_mod_cast palette_pos b r
    apply (log_le_log hR le).trans
    rw [log_mul hp.ne' (by positivity), log_pow]
    norm_num
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ d*v by positivity)
  have h3 : log ((1:ℝ)/2) ≥ -1 := by
    rw [one_div,log_inv]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold scale overhead
  constructor
  · have x : 0 ≤ (d:ℝ)*v*((2*log (palette b r)+2)*log (d+1)) := by
      have := log_nonneg (show (1:ℝ) ≤ d+1 by linarith)
      positivity
    linarith
  linarith

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

variable (A : ∀ i, E i → Finset W)

theorem upper_scale {b t r R n : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (hd : 1 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i)) :
    let k := scale b r (Fintype.card W) (Fintype.card I)
    ratio (family A) R t n ≤ price b * k / L A (k/t) := by
  intro k
  obtain ⟨hk,entropy⟩ := scale_budget b (Fintype.card W) hd hR
  have hpos : 0 < k := zero_lt_one.trans_le hk
  have hL : 0 < L A (k/t) := zero_lt_one.trans_le (size_of_large_scale A ht ht' hk)
  by_cases small : 2*b^2*t ≤ Fintype.card (∀ i, E i)
  · have sp : (base b:ℝ)*R^2 ≤ 1/2 * (palette b R:ℝ) := by
      unfold palette
      push_cast
      linarith
    apply (interpolate_finite A hb bound inj hr ht small (by norm_num : (0:ℝ)<1/2)
      le_rfl hk (palette_pos b R) sp entropy).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold price; nlinarith [sq_nonneg (b:ℝ)]) hpos.le) hL.le
  have large : (Fintype.card (∀ i, E i):ℝ) ≤ 2*(b:ℝ)^2*t := by
    exact_mod_cast (lt_of_not_ge small).le
  apply (ratio_one _ _ _ _).trans
  rw [le_div_iff₀ hL,one_mul]
  apply (L_le A _).trans
  have hp : (0:ℝ) < t := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left large hpos.le).trans
  unfold price
  nlinarith [mul_pos hpos hp]

theorem all_demands {b t r R : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (hd : 1 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i)) :
    let k := scale b r (Fintype.card W) (Fintype.card I)
    1 / L A (1/t) ≤ delta A R t ∧
    delta A R t ≤ price b * k / L A (k/t) ∧
    price b * k / L A (k/t) ≤ price b * k / L A (1/t) := by
  intro k
  have hk : 1 ≤ k := (scale_budget b (Fintype.card W) hd hR).1
  have hL : 0 < L A (1/t) := zero_lt_one.trans_le (size_of_large_scale A ht ht' le_rfl)
  refine ⟨?_,ciSup_le (fun _ => upper_scale A hb bound inj hr hd hR ht ht'),?_⟩
  · exact (div_le_iff₀ hL).mpr (by rw [mul_comm]; exact lower A inj hr ht ht')
  have kp : 0 < k := zero_lt_one.trans_le hk
  exact div_le_div_of_nonneg_left (by unfold price; positivity) hL
    (L_mono A (div_le_div_of_nonneg_right hk (by positivity)))

variable {J : Type} [Fintype J] [Nonempty J]

def factors (G : J → Finset W) (d : ℕ) (_i : Fin d) := G

/-- Theorem 3.2, with a larger denominator in the middle bound.
There is no sequence restriction on the integer demand. -/
theorem power_bounds (G : J → Finset W) (inj : Function.Injective G)
    {r : ℕ} (uniformG : ∀ j, (G j).card = r) (d t : ℕ)
    (hd : 1 ≤ d) (ht : 1 ≤ t) (ht' : t ≤ Fintype.card J ^ d) :
    let b := Fintype.card J
    let v := Fintype.card W
    let A := factors G d
    let k := scale b r v d
    Tendsto (ratio (family A) (d*r) t) atTop (𝓝 (delta A (d*r) t)) ∧
    1 / L A (1/t) ≤ delta A (d*r) t ∧
    delta A (d*r) t ≤ price b*k / L A (k/t) ∧
    price b*k / L A (k/t) ≤ price b*k / L A (1/t) := by
  intro b v A k
  have hu : uniform A (d*r) := by
    simpa using uniform_sum A (fun _ => r) (fun _ j => uniformG j)
  have hs : t ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using ht'
  refine ⟨convergence A (fun _ => inj) hu hs,?_⟩
  simpa [k,v,b] using all_demands A (b := b) (r := r)
    (show 1 ≤ b from Fintype.card_pos) (fun _ => le_rfl) (fun _ => inj) hu
    (by simpa using hd) (by simp) ht hs
