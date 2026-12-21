import EvenKhintchine.Odd

/-! Reduction to a uniform bound for the log ratio, and a separate deficit estimate. -/
noncomputable section
open Set Filter Topology Real
namespace EK.Transition

def level (k : ℕ) := log ((2*k+3:ℕ):ℝ)
def tilt (k : ℕ) (f : ℝ → ℝ) (p : ℝ) := f p - (3-p)*level k/2
def difference (m : ℕ) (p : ℝ) :=
  if p = 2 then entropy (flat (m+1)) - entropy (flat m)
  else moment (flat (m+1)) p - moment (flat m) p

structure RatioBound (k : ℕ) (f : ℝ → ℝ) (B : ℝ) : Prop where
  cont : ContinuousOn f (Icc 2 3)
  lip : ∀ p ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (2:ℝ) 3, p ≤ q → |f q - f p| ≤ B*(q-p)
  agrees : ∀ p ∈ Ico (2:ℝ) 3, ∃ c : ℝ, 0 < c ∧ difference (2*k+2) p = c * tilt k f p

theorem ratio_root {k : ℕ} {f : ℝ → ℝ} {B : ℝ} (h : RatioBound k f B)
    (hl : 2*(B+2) < level k) (hf : f 3 ∈ Ioo 0 2) :
    ∃ q, Crossing (2*k+2) q ∧ entropy (flat (2*k+2+1)) < entropy (flat (2*k+2)) ∧
      (3-q)*level k = 2*f q ∧ |f q - f 3| ≤ B*(3-q) ∧
      3-q ≤ 4/(level k - 2*B) := by
  have hm : StrictMonoOn (tilt k f) (Icc 2 3) := by
    intro x hx y hy hxy
    have hh := (abs_le.mp (h.lip _ hx _ hy hxy.le)).1
    unfold tilt
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hxy)]
  have h2 : tilt k f 2 < 0 := by
    have hh := (abs_le.mp (h.lip 2 (by norm_num) 3 (by norm_num) (by norm_num))).1
    unfold tilt
    linarith [hf.2]
  have h3 : 0 < tilt k f 3 := by simpa [tilt] using hf.1
  have hc : ContinuousOn (tilt k f) (Icc 2 3) := h.cont.sub (by fun_prop)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨h2.le,h3.le⟩)
  have hi : q ∈ Ioo (2:ℝ) 3 := ⟨lt_of_le_of_ne hq.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hq.2 (by rintro rfl; linarith)⟩
  have hd (p : ℝ) (hp : p ∈ Ioo (2:ℝ) 3) : ∃ c : ℝ, 0 < c ∧
      moment (flat (2*k+2+1)) p - moment (flat (2*k+2)) p = c * tilt k f p := by
    simpa [difference,hp.1.ne'] using h.agrees p ⟨hp.1.le,hp.2⟩
  have hj := h.lip q hq 3 (by norm_num) hq.2
  have ht : (3-q)*level k = 2*f q := by unfold tilt at he; linarith
  refine ⟨q,⟨hi,?_,?_,?_⟩,?_,ht,by rwa [abs_sub_comm],?_⟩
  · intro p hp hpq
    obtain ⟨c,hc',hd'⟩ := hd p ⟨hp,hpq.trans hi.2⟩
    have hn := hm ⟨hp.le,hpq.le.trans hq.2⟩ hq hpq
    rw [he] at hn
    exact sub_neg.mp (hd' ▸ mul_neg_of_pos_of_neg hc' hn : _)
  · obtain ⟨c,-,hd'⟩ := hd q hi
    rw [he,mul_zero] at hd'
    exact sub_eq_zero.mp hd'
  · intro p hp hpq
    obtain ⟨c,hc',hd'⟩ := hd p ⟨hi.1.trans hp,hpq⟩
    have hn := hm hq ⟨hq.1.trans hp.le,hpq.le⟩ hp
    rw [he] at hn
    exact sub_pos.mp (hd'.symm ▸ mul_pos hc' hn : _)
  · obtain ⟨c,hc',hd'⟩ := h.agrees 2 (by norm_num)
    simp only [difference,if_true] at hd'
    exact sub_neg.mp (hd'.symm ▸ mul_neg_of_pos_of_neg hc' h2 : _)
  · rw [le_div_iff₀ (by linarith : 0 < level k - 2*B)]
    linarith [(abs_le.mp hj).1,hf.2]

theorem roots_of_estimates (f : ℕ → ℝ → ℝ) (B : ℝ)
    (ht : Tendsto (fun k => f k 3) atTop (𝓝 (log 2)))
    (h : ∀ᶠ k in atTop, RatioBound k (f k) B) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 3) ∧
      Tendsto (fun k => (3-q k)*level k) atTop (𝓝 (2*log 2)) ∧
      ∀ᶠ k in atTop, Crossing (2*k+2) (q k) ∧
        entropy (flat (2*k+3)) < entropy (flat (2*k+2)) ∧
        (3-q k)*level k = 2*f k (q k) := by
  have hl : Tendsto level atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2*k+3 by omega) tendsto_id))
  have hf : ∀ᶠ k in atTop, f k 3 ∈ Ioo 0 2 :=
    ht.eventually (Ioo_mem_nhds (log_pos (by norm_num)) (by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((h.and (hl.eventually (eventually_gt_atTop
    (2*(B+2))))).and hf)
  choose! q hq using fun k hk => ratio_root (hK k hk).1.1 (hK k hk).1.2 (hK k hk).2
  have hs : Tendsto (fun k => 3-q k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (f:=fun _ => (4:ℝ)) (show Tendsto (fun k => level k - 2*B) atTop atTop from tendsto_atTop.2 fun b => (hl.eventually (eventually_ge_atTop (b+2*B))).mono fun k hk => by change b+2*B ≤ level k at hk; linarith))
    · filter_upwards [eventually_ge_atTop K] with k hk using sub_nonneg.mpr (hq k hk).1.inside.2.le
    · filter_upwards [eventually_ge_atTop K] with k hk using (hq k hk).2.2.2.2
  have he : Tendsto (fun k => f k (q k) - f k 3) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun k => B*(3-q k)) atTop (𝓝 0) by simpa using hs.const_mul B)
      (Eventually.of_forall fun k => abs_nonneg _)
    filter_upwards [eventually_ge_atTop K] with k hk using (hq k hk).2.2.2.1
  refine ⟨q,?_,?_,?_⟩
  · simpa using hs.const_sub 3
  · have ht' : Tendsto (fun k => f k (q k)) atTop (𝓝 (log 2)) := by
      simpa using he.add ht
    apply (ht'.const_mul 2).congr'
    filter_upwards [eventually_ge_atTop K] with k hk using (hq k hk).2.2.1.symm
  · filter_upwards [eventually_ge_atTop K] with k hk
    exact ⟨(hq k hk).1,(hq k hk).2.1,(hq k hk).2.2.1⟩

theorem uniform_of_estimates (f : ℕ → ℝ → ℝ) (B c : ℝ) (hc : 0 < c)
    (ht : Tendsto (fun k => f k 3) atTop (𝓝 (log 2)))
    (h : ∀ᶠ k in atTop, RatioBound k (f k) B)
    (hg : ∀ᶠ k : ℕ in atTop, ∀ p : ℝ, 2 < p → p < 3 → Gap (2*k+2) c p) :
    UniformOdd := by
  obtain ⟨q,-,hlim,hq⟩ := roots_of_estimates f B ht h
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hq.and hg)
  refine ⟨K,c,q,hc,hlim,?_⟩
  intro k hk m
  obtain ⟨⟨ht',hlog,-⟩,hg'⟩ := hK k hk
  exact ⟨ht',log_classify (by omega) ht' hc hg' hlog,
    fun p hp hu => ⟨hg' p hp hu, classify ht' hc hp hu (hg' p hp hu)⟩⟩
end EK.Transition
