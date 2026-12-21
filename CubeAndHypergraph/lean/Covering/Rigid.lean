import Covering.Dominance

/-! Unique minimizing tilt, pointwise multiplicities and stability. -/
open Real Filter Finset Topology
noncomputable section
namespace Covers.Product
open Tilt

variable {W J : Type} [Fintype J] [DecidableEq W] (G : J → Finset W)
    {τ υ a b : ℝ} {f g : W → W}

lemma coarse_strict (h : refines g f) (ha : a < 1)
    (hne : logMultiplicity G g ≠ logMultiplicity G f) :
    Z (logMultiplicity G f) a < Z (logMultiplicity G g) a := by
  apply sum_lt_sum (fun j _ => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (log_mono G h j) (sub_nonpos.mpr ha.le)))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨j,mem_univ _,exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left ((log_mono G h j).lt_of_ne hj) (sub_neg.mpr ha))⟩

structure Rigid (τ a : ℝ) (f : W → W) : Prop where
  legal : proper G f
  interior : a ∈ Set.Ioo (0:ℝ) 1
  lower : ∀ g, proper G g → ∀ z ∈ Set.Icc (0:ℝ) 1,
    z ≠ a ∨ logMultiplicity G g ≠ logMultiplicity G f →
      objective G τ f a < objective G τ g z

variable {G}
lemma Rigid.ordered (h : Rigid G τ a f) (h' : Rigid G υ b g) (hab : a < b) : τ < υ := by
  have hs := h.lower g h'.legal b (Set.Ioo_subset_Icc_self h'.interior) (.inl hab.ne')
  have ht := h'.lower f h.legal a (Set.Ioo_subset_Icc_self h.interior) (.inl hab.ne)
  unfold objective at hs ht
  by_contra! h
  nlinarith only [hs,ht,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab.le)]

variable [Nonempty J] [Fintype W]

lemma Rigid.exact_rate (h : Rigid G τ a f) :
    objective G τ f a = rate G τ ∧
    ∀ g, proper G g → ∀ z ∈ Set.Icc (0:ℝ) 1,
      objective G τ g z = rate G τ ↔ z = a ∧ logMultiplicity G g = logMultiplicity G f := by
  have hle := (rate_spec G τ).2 f h.legal a (Set.Ioo_subset_Icc_self h.interior)
  have h' (g) (hg : proper G g) (z) (hz : z ∈ Set.Icc (0:ℝ) 1)
      (he : objective G τ g z = rate G τ) : z = a ∧ logMultiplicity G g = logMultiplicity G f := by
    by_contra! hn
    exact (h.lower g hg z hz (or_iff_not_imp_left.mpr fun he => hn (not_not.mp he))).not_ge
      (he.le.trans hle)
  have he : objective G τ f a = rate G τ := by
    obtain ⟨g,hg,z,hz,he⟩ := (rate_spec G τ).1
    obtain ⟨rfl,hm⟩ := h' _ hg z hz he
    rwa [objective,hm] at he
  refine ⟨he,fun g hg z hz => ⟨h' g hg z hz,?_⟩⟩
  rintro ⟨rfl,hm⟩
  rw [objective,hm]
  exact he

def wins (G : J → Finset W) (τ : ℝ) (f : W → W) :=
  proper G f ∧ ∀ g, proper G g → ∀ z ∈ Set.Icc (0:ℝ) 1,
    objective G τ g z = rate G τ → logMultiplicity G g = logMultiplicity G f

theorem Rigid.stable (h : Rigid G τ a f) :
    ∀ᶠ t in 𝓝 τ, wins G t f := by
  suffices h' : ∀ᶠ t in 𝓝 τ, ∀ g, proper G g → ∀ z ∈ Set.Icc (0:ℝ) 1,
      objective G t g z = rate G t → logMultiplicity G g = logMultiplicity G f from
    h'.mono fun _ ht => ⟨h.legal,ht⟩
  apply eventually_all.mpr
  intro g
  by_cases hg : proper G g
  · by_cases hn : logMultiplicity G g = logMultiplicity G f
    · exact Eventually.of_forall fun _ _ _ _ _ => hn
    have hc : Continuous (objective G τ g) :=
      ((Z_cont _).log fun _ => (Z_pos ..).ne').sub (by fun_prop)
    obtain ⟨u,hu,hum⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
      hc.continuousOn
    have hh := h.lower g hg u hu (.inr hn)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨objective G τ g u - objective G τ f a,sub_pos.mpr hh,?_⟩
    intro t ht _ z hz he
    have hx : objective G τ g u ≤ objective G τ g z := hum hz
    have hy := he.le.trans ((rate_spec G t).2 f h.legal a (Set.Ioo_subset_Icc_self h.interior))
    have hab : |(a-z)*(t-τ)| ≤ |t-τ| := by
      rw [abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [h.interior.1,h.interior.2,hz.1,hz.2]
    rw [Real.dist_eq] at ht
    have hk' := (neg_le_abs _).trans_lt (hab.trans_lt ht)
    unfold objective at ht hx hy hk'
    exfalso
    linarith only [hk',hx,hy]
  exact Eventually.of_forall fun _ h' => (hg h').elim

end Covers.Product
