import SmallCaps.WidthLower
import SmallCaps.WidthBranches

/-! The width exclusion formulas, conditional on localization and the
strict eventual stop-loss comparison. -/
noncomputable section
namespace SmallCaps
open Real Finset

variable {m j n : ℕ} {ε Λ b θ t : ℝ} {a : Vec n} {f : Cube n → ℝ}

structure WidthData (m j : ℕ) (ε Λ : ℝ) : Prop where
  band : Band m j ε
  window : BandWindow ε Λ
  stop : Stop Λ
  localize : ∀ {n : ℕ} (a : Vec n), normSq a = 1 → cap a (u m / M j) →
    M j ≤ moment a → ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h

/-- Choose the relative span once for both problems and all excluded widths. -/
theorem eventual_width_data (hsum : YuComparison) (hr : BandRigidity) :
    ∃ α : ℝ, 0 < α ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → ∀ r : ℕ, (r:ℝ) ≤ α*m →
      ∃ ε Λ : ℝ, WidthData m (m+2+2*r) ε Λ := by
  obtain ⟨η,hη,m₀,hr⟩ := hr
  obtain ⟨Λ,hΛ,hstop⟩ := scaled_stop hsum
  let C := max Λ large
  have hC : 0 < C := large_pos.trans_le (le_max_right _ _)
  have hd := sub_pos.mpr (response_lt C)
  let ε := min (min η (1/1000)) (min (1/(48*C^2)) ((1-response C)/8))
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ 1/1000 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : ε ≤ 1/(48*C^2) := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : ε ≤ (1-response C)/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hg : BandWindow ε Λ := by
    refine ⟨hΛ,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 48*C^2)).mp h₃
    · change ε ≤ 13/2*(1-response C)
      linarith only [h₄,hd]
  obtain ⟨m₁,hm₁⟩ := exists_nat_gt (4/ε)
  refine ⟨ε/4,by positivity,max m₀ m₁,?_⟩
  intro m hm ho r h
  obtain ⟨hm0,hm1⟩ := max_le_iff.mp hm
  have hsize := (div_lt_iff₀ he).mp (hm₁.trans_le (Nat.cast_le.mpr hm1))
  have w := band_of_span ho he h₂ r (by push_cast; linarith only [hsize,h])
  exact ⟨ε,Λ,w,hg,hstop,hr hm0 h₁ w⟩

namespace WidthData
variable (d : WidthData m j ε Λ)
include d

theorem cap_K (hb : Kinterval m b) (hc : unitCap a b) : cap a (u m / M j) := by
  have hx := M_antitone_odd (odd_two d.band.left) d.band.right d.band.order
  exact fun i => ((hc.2 i).trans (common_cap d.band.left hb)).trans
    (div_le_div_of_nonneg_left (u_pos d.band.left.pos).le (M_pos d.band.right.pos) hx)

theorem cap_F (hb : Finterval m θ) (hc : cap (coeff f) θ) (hp : M j ≤ √(W f)) :
    cap (direction f) (u m / M j) := by
  intro i
  rw [direction, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right ((hc i).trans hb.2.le) (sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (u_pos d.band.left.pos).le (M_pos d.band.right.pos) hp)

theorem dichotomy_K (hb : Kinterval m b) (hc : unitCap a b) (hout : outsideK m j a)
    (hp : M j ≤ moment a) : (flat j a ∧ moment a = M j) ∨ moment a < G m b := by
  have e : E (fun x => sg (lin a x) * lin a x) = moment a := by simp only [sg_mul,moment]
  have hcap := d.cap_K hb hc
  obtain ⟨s,h,hn⟩ := d.localize a hc.1 hcap hp
  rcases d.band.separate hc.1 hcap (f := fun x => sg (lin a x))
      (fun _ => sg_bound _) (hp.trans e.ge) hn (.inl hout) with ⟨ha,_,hv⟩|⟨hs,hlo⟩
  · exact .inl ⟨ha,e.symm.trans hv⟩
  exact .inr (d.band.short_K d.window d.stop hb hc hs hlo)

theorem dichotomy_F (hb : Finterval m θ) (ht : slope m θ t) (hf : bounded f)
    (hc : cap (coeff f) θ) (hout : outsideF m j f) (hp : V j ≤ W f) :
    (majority j f ∧ W f = V j) ∨ W f < J m θ t := by
  have hw := lt_of_lt_of_le (sq_pos_of_pos (M_pos d.band.right.pos)) hp
  have hw' := Real.le_sqrt_of_sq_le hp
  have hcap := d.cap_F hb hc hw'
  obtain ⟨ha,he⟩ := normalize hw
  obtain ⟨s,h,hn⟩ := d.localize _ ha hcap (hw'.trans (project hf hw))
  rcases d.band.separate ha hcap hf (hw'.trans he.ge) hn (.inr hout) with ⟨_,hmaj,hv⟩|⟨hs,hlo⟩
  · left
    refine ⟨hmaj, ?_⟩
    rw [V, ← hv, he, Real.sq_sqrt hw.le]
  exact .inr (d.band.short_F d.window d.stop ht hb hf hc hw hw' hs hlo)

theorem outside_K (hb : Kinterval m b) :
    IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
    (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
    ∀ {n : ℕ} (a : Vec n), unitCap a b → outsideK m j a →
      (moment a = max (M j) (G m b) ↔ flat j a ∧ G m b ≤ M j) := by
  have hu : ∀ v ∈ outsideKset m j b, v ≤ M j ∨ v < G m b := by
    rintro _ ⟨n,a,ha,hout,rfl⟩
    rcases le_total (moment a) (M j) with hv|hv
    · exact .inl hv
    exact (d.dichotomy_K hb ha hout hv).imp_left (fun he => he.2.le)
  obtain ⟨hl,hm⟩ := two_values (outsideK_flat d.band hb)
    (fun _ hv => outsideK_gaussian d.band.left d.band.right hb hv) hu
  exact ⟨hl,hm,fun a ha hout => (classify (d.dichotomy_K hb ha hout)
    (flatValue d.band.right a)).2⟩

theorem outside_F (hb : Finterval m θ) (ht : slope m θ t) :
    IsLUB (outsideFset m j θ) (max (V j) (J m θ t)) ∧
    (max (V j) (J m θ t) ∈ outsideFset m j θ ↔ J m θ t ≤ V j) ∧
    ∀ {n : ℕ} (f : Cube n → ℝ), boolean f → cap (coeff f) θ → outsideF m j f →
      (W f = max (V j) (J m θ t) ↔ majority j f ∧ J m θ t ≤ V j) := by
  have hu : ∀ v ∈ outsideFset m j θ, v ≤ V j ∨ v < J m θ t := by
    rintro _ ⟨n,f,hf,hc,hout,rfl⟩
    rcases le_total (W f) (V j) with hv|hv
    · exact .inl hv
    exact (d.dichotomy_F hb ht (fun x => (hf x).le) hc hout hv).imp_left (fun he => he.2.le)
  obtain ⟨hl,hm⟩ := two_values (outsideF_major d.band hb)
    (fun _ hv => outsideF_gaussian d.band.left d.band.right ht hv) hu
  exact ⟨hl,hm,fun f hf hc hout => (classify
    (d.dichotomy_F hb ht (fun x => (hf x).le) hc hout) (majorValue d.band.right f)).2⟩

end WidthData

theorem width_reduction (hsum : YuComparison) (hr : BandRigidity) : WidthExclusion := by
  obtain ⟨α,hα,m₀,hw⟩ := eventual_width_data hsum hr
  refine ⟨α,hα,m₀,?_⟩
  intro m hm ho r h
  obtain ⟨ε,Λ,d⟩ := hw m hm ho r h
  exact ⟨fun _ hb => d.outside_K hb,fun _ hb =>
    ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hb.1) hb.2,
      fun _ ht => d.outside_F hb ht⟩⟩

theorem width_from_endpoint (hsum : YuComparison) (hep : PositiveEndpoint) :
    WidthExclusion :=
  width_reduction hsum (band_rigidity_of_endpoint hep)

end SmallCaps
