import Covering.Threshold

/-!
The window estimate for every product. A larger logarithmic shift suffices
when there are too few factors with homomorphic edge number at least two.
-/
open Real Finset
noncomputable section
namespace Covers.Product
open Classical Law Gauss
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

def active := univ.filter fun i => 2 ≤ homNumber (A i)

omit [Fintype W] in
theorem inactive_profile {b : ℕ} (bound : ∀ i, Fintype.card (E i) ≤ b) :
    ∃ f, valid A f ∧ ∀ w, log (Fintype.card (∀ i, E i)) ≤
      logMass A f w + width b * (active A).card := by
  choose f hf hc using fun i => realizedOnVertices (A i)
  refine ⟨f,hf,?_⟩
  intro w
  have he (i : I) : log (Fintype.card (E i)) ≤ logs A f i (w i) +
      if 2 ≤ homNumber (A i) then width b else 0 := by
    split
    next h =>
      have hp : (0:ℝ) < Fintype.card (E i) := by exact_mod_cast Fintype.card_pos
      have hu := log_le_log hp (show (Fintype.card (E i):ℝ) ≤ b by exact_mod_cast bound i)
      have hh : 0 ≤ logs A f i (w i) := (width_bound _ (bound i) _).1
      unfold width
      linarith
    next h =>
      have eq : ∀ j k, colors A f i j = colors A f i k := by
        have h1 : (univ.image (colors A f i)).card ≤ 1 :=
          (hc i).trans (by omega)
        exact fun _ _ => card_le_one.mp h1 _ (mem_image_of_mem _ (mem_univ _))
          _ (mem_image_of_mem _ (mem_univ _))
      have hfib : Cap.fiber (colors A f i) (colors A f i (w i)) = univ :=
        filter_true_of_mem fun j _ => eq j _
      rw [logs, surprisal, hfib,card_univ,add_zero]
  rw [Fintype.card_pi, Nat.cast_prod, log_prod (fun _ _ => by positivity)]
  apply (sum_le_sum (s := univ) fun i _ => he i).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,mul_comm _ (width b)]
  exact le_rfl

lemma shift_nn (b r v d : ℕ) : 0 ≤ shift b r v d :=
  add_nonneg (log_nonneg (D_ge ..)) (mul_nonneg (by norm_num) (log_nonneg (by simp)))

def fullShift (b r v d : ℕ) :=
  shift b r v d + width b * (log (2*(b:ℝ)^2) + shift b r v d) / Blocks.gap b

lemma shift_le {b : ℕ} (hb : 2 ≤ b) (r v d : ℕ) :
    shift b r v d ≤ fullShift b r v d := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hv : 0 ≤ log (2*(b:ℝ)^2) := log_nonneg (by nlinarith)
  have ht : 1 ≤ b := by omega
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (width_pos ht).le (add_nonneg hv (shift_nn ..))) (Blocks.gap_pos ht).le)

omit [DecidableEq I] in
lemma shift_exp_full {b : ℕ} (hb : 2 ≤ b) (r v d : ℕ) :
    exp (-fullShift b r v d) ≤ 7*slack d :=
  (exp_le_exp.mpr (neg_le_neg (shift_le hb r v d))).trans (shift_exp ..)

variable {b R r t : ℕ} (hb : 2 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    (hd : 3 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
include hb bound inj hr ht ht' hd hR

theorem full_window :
    window A R t (fullShift b r (Fintype.card W) (Fintype.card I)) (7*slack (Fintype.card I)) := by
  let d := Fintype.card I
  let v := Fintype.card W
  have hm := eff_mem A inj hr ht ht'
  refine ⟨hm,fun f hf => (eff_upper_cdf A inj hr ht ht' f hf _).trans
    (add_le_add le_rfl (shift_exp_full hb ..)),?_⟩
  by_cases h : log (2*(b:ℝ)^2) + shift b r v d ≤ Blocks.gap b * (active A).card
  · have h' (i) (hi : i ∈ active A) := (mem_filter.mp hi).2
    obtain ⟨_,_,f,hf,hf'⟩ := uniform_window A hb bound inj hr hd hR ht ht'
      (Or.inr ⟨active A,h',h⟩)
    exact ⟨f,hf,((flat _).cdf_mono (logMass A f)
      (sub_le_sub_left (shift_le hb r v d) _)).trans hf'⟩
  obtain ⟨f,hf,hg⟩ := inactive_profile A bound
  have hu : width b * (active A).card < fullShift b r v d := by
    have hh : 1 ≤ b := by omega
    apply lt_of_lt_of_le _ (le_add_of_nonneg_left (shift_nn ..))
    rw [lt_div_iff₀ (Blocks.gap_pos hh)]
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) (width_pos hh)]
  have hlog := log_le_log (show (0:ℝ) < t by positivity)
    (show (t:ℝ) ≤ Fintype.card (∀ i, E i) by exact_mod_cast ht')
  refine ⟨f,hf,le_trans (b := 0) ?_ (add_nonneg hm.1.le
      (mul_nonneg (by norm_num) (slack_pos _).le))⟩
  apply Law.le
  intro w
  have he : ¬logMass A f w ≤ log t - fullShift b r v d := by linarith [hg w]
  change step _ (log t - fullShift b r v d) ≤ 0
  rw [step, if_neg he]

theorem quantile_window (z : ℝ) (he : 28*slack (Fintype.card I) ≤ η z) :
    let w := fullShift b r (Fintype.card W) (Fintype.card I)
    (log t ≤ Q A z - C z * width b → efficiency A R t < Φ z) ∧
    (Q A z + C z * width b + w ≤ log t → Φ z < efficiency A R t) := by
  intro w
  refine ⟨below A hb bound inj hr ht ht' z he,?_⟩
  intro h
  obtain ⟨_,_,f,hf,hf'⟩ := full_window A hb bound inj hr ht ht' hd hR
  have hq := (Q_spec A z).2 f hf
  have hs := (profile_quantile A (by omega) bound f z he).2
  have hh : position A z f + C z * width b ≤ log t - w := by linarith
  have he' := hs.trans_le (((flat _).cdf_mono (logMass A f) hh).trans hf')
  linarith
end Covers.Product
