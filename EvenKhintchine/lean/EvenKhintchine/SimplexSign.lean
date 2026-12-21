import EvenKhintchine.Divided

noncomputable section
namespace EK.Simplex
open Real Set
variable {n : ℕ} {a p q t : ℝ}

def ratioH (a t q : ℝ) := H a t q / (1-a*t)^q

theorem power_convex {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun u : ℝ => x^u) := by
  have hl : log x ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (log_neg hx h).ne
    · exact (log_pos h).ne'
  refine ⟨convex_univ,?_⟩
  intro u _ v _ huv r s hr hs he
  simp only [smul_eq_mul,rpow_def_of_pos hx]
  rw [show log x*(r*u+s*v)=r*(log x*u)+s*(log x*v) by ring]
  exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) (fun h => huv (mul_left_cancel₀ hl h))
    hr hs he

theorem ratio_strict (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    StrictConvexOn ℝ Set.univ (ratioH a t) := by
  have h0 := right_pos ha ht.2.le
  have ha' := ha.1
  have ht' := ht.1
  have h1 : 1 < (1+a*t)/(1-a*t) := (one_lt_div h0).mpr (by nlinarith)
  have h2 : 0 < (1-a)*t/(1-a*t) :=
    div_pos (mul_pos (sub_pos.mpr ha.2) ht') h0
  have h3 : (1-a)*t/(1-a*t) < 1 := (div_lt_one h0).mpr (by linarith [ht.2])
  have hf (q : ℝ) : ratioH a t q =
      (1-t)*((1+a*t)/(1-a*t))^q - (1+t) + 2*((1-a)*t/(1-a*t))^q := by
    have h4 : 0 < 1-a := sub_pos.mpr ha.2
    rw [ratioH,H,div_rpow (by positivity) h0.le,div_rpow (by positivity) h0.le,
      mul_rpow h4.le ht'.le]
    have h5 : 0 < (1-a*t)^q := by positivity
    rw [add_div,sub_div,mul_div_cancel_right₀ _ h5.ne']
    ring
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy r s hr hs he
  have hh := (power_convex (zero_lt_one.trans h1) h1.ne').2 hx hy hxy hr hs he
  have hk := (power_convex h2 h3.ne).2 hx hy hxy hr hs he
  simp only [smul_eq_mul,hf] at hh hk ⊢
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr ht.2),hk,
    congrArg (fun z => (1+t)*z) he]

theorem ratio_compare (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (h1 : 1 < p) (h2 : p < q) :
    ratioH a t p/(p-1) < ratioH a t q/(q-1) := by
  have h := (ratio_strict ha ht).secant_strict_mono (mem_univ (1:ℝ)) (mem_univ p)
    (mem_univ q) h1.ne' (h1.trans h2).ne' h2
  rwa [show ratioH a t 1 = 0 by rw [ratioH,H_one,zero_div],sub_zero,sub_zero] at h

theorem H_positive (hn : 4 ≤ n) (ht : t ∈ Ioo (0:ℝ) 1) (hq : 2 ≤ q) :
    0 < H (alpha n) t q := by
  have ha := alpha_mem (show 3 ≤ n by omega)
  have h2 : 0 < H (alpha n) t 2 := by
    rw [H_two]
    have h := alpha_half hn
    have hx := sub_pos.mpr ht.2
    have ht' := ht.1
    have hz : 0 < 2*alpha n-1+alpha n^2*t :=
      add_pos_of_nonneg_of_pos (by linarith) (by positivity)
    positivity
  rcases eq_or_lt_of_le hq with rfl|hu
  · exact h2
  have h0 := right_pos ha ht.2.le
  have h1 : 0 < ratioH (alpha n) t 2/(2-1) :=
    div_pos (div_pos h2 (by positivity)) (by norm_num)
  have hh := h1.trans (ratio_compare ha ht (by norm_num) hu)
  rwa [lt_div_iff₀ (by linarith : 0 < q-1),zero_mul,ratioH,
    lt_div_iff₀ (by positivity),zero_mul] at hh

theorem H_three_only (ht : t ∈ Ioo (0:ℝ) 1) (hq : 1 < q) (he : H (alpha 3) t q = 0) :
    q = 3 := by
  have ha := alpha_mem (n:=3) (by decide)
  have h1 : ratioH (alpha 3) t q = 0 := by rw [ratioH,he,zero_div]
  have h2 : ratioH (alpha 3) t 3 = 0 := by rw [ratioH,H_three,zero_div]
  rcases lt_trichotomy q 3 with h|h|h
  · have hr := ratio_compare ha ht hq h
    simp [h1,h2] at hr
  · exact h
  · have hr := ratio_compare ha ht (by norm_num) h
    simp [h1,h2] at hr

theorem path_increase (ha : a ∈ Ioo (0:ℝ) 1) (hp : 2 < p) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y)
    (hs : ∀ z ∈ Ioo x y, 0 < H a z (p-1)) : path a p x < path a p y := by
  have h {z : ℝ} (hz : z ∈ Ioo x y) :
      ∃ c, 0 < c ∧ HasDerivAt (path a p) (c*H a z (p-1)) z :=
    path_deriv ha hp ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ hxy (path_cont ha.1 hp).continuousOn
    (fun _ ht => (h ht).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨c,hc,hd⟩ := h hz
  rw [hd.deriv] at he
  have h1 := (mul_pos hc (hs z hz)).trans_eq he
  rwa [lt_div_iff₀ (sub_pos.mpr hxy),zero_mul,sub_pos] at h1

theorem path_endpoint (hn : 3 ≤ n) (hp : 2 < p) (ht : t ∈ Icc (0:ℝ) 1)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, path (alpha n) p x ≤ path (alpha n) p t) :
    t = 0 ∨ t = 1 ∨ (n = 3 ∧ p = 4) := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · exact .inl h.symm
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · exact .inr (.inl h')
  have ht' := mem_Ioo.mpr ⟨h,h'⟩
  have ha := alpha_mem hn
  obtain ⟨c,hc,hd⟩ := path_deriv ha hp ht'
  have h1 : IsLocalMax (path (alpha n) p) t :=
    (show IsMaxOn (path (alpha n) p) (Icc (0:ℝ) 1) t from fun _ hx => hm _ hx).isLocalMax (Icc_mem_nhds h h')
  have hz := (mul_eq_zero.mp (h1.hasDerivAt_eq_zero hd)).resolve_left hc.ne'
  rcases eq_or_lt_of_le hn with rfl|hn'
  · exact .inr (.inr ⟨rfl,by linarith [H_three_only ht' (by linarith) hz]⟩)
  rcases lt_or_ge (p-1) 2 with hu|hu
  · have hl := path_increase ha hp h.le le_rfl h' (fun _ hy =>
      H_after (by linarith) hu ha ht' hz hy)
    exact (hl.not_ge (hm 1 (by norm_num))).elim
  · exact ((H_positive hn' ht' hu).ne' hz).elim
end EK.Simplex
