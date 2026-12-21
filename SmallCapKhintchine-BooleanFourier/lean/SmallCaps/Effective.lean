import SmallCaps.WidthRecovery

/-! Finite sufficient conditions for the original and exclusion envelopes.
No numerical value of the localization or comparison witness is assumed here. -/
noncomputable section
namespace SmallCaps
open Real Finset

/-- One fixed tolerance in the fourth-mass test. -/
def FixedPeak (δ : ℝ) : Prop :=
  ∀ {n : ℕ} (a : Vec n), normSq a = 1 → fourth a ≤ δ →
    normalizedError (moment a) ≤ (1+1/1000000)*fourth a ∧
    ((1-δ)*fourth a ≤ normalizedError (moment a) →
      ∃ r : ℝ, 0 < r ∧ fourth a ≤ (1+1/1000000)*r^2 ∧
        ∃ p : Fin n → ℤ, Odd (∑ i, p i) ∧
          (∑ i, (|a i| - r*p i)^2) ≤ (1/1000000)*r^2)

/-- A cap-only test. A direct proof can bypass the unrestricted endpoint. -/
def CapPeak (δ : ℝ) : Prop :=
  ∀ {n : ℕ} (a : Vec n) {B : ℝ}, normSq a = 1 → cap a B → B^2 ≤ δ →
    (1-δ)*B^2 ≤ normalizedError (moment a) →
      ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h

variable {δ ε Λ : ℝ} {m j : ℕ}

theorem fixed_peak_of_endpoint (hep : PositiveEndpoint) :
    ∃ δ : ℝ, 0 < δ ∧ FixedPeak δ :=
  hep (1/1000000) (by norm_num)

theorem cap_peak_of_fixed (h : FixedPeak δ) : CapPeak (min δ (1/100)) := by
  intro n a B ha hc hb hv
  have hq := fourth_cap ha hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  obtain ⟨hu,hi⟩ := h a ha (hq.trans h₁)
  have he : min δ (1/100) ≤ 1/100 := min_le_right _ _
  have hl : (1-δ)*fourth a ≤ normalizedError (moment a) := by
    have hq0 : 0 ≤ fourth a := by unfold fourth; positivity
    apply le_trans _ hv
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hq0).trans
      (mul_le_mul_of_nonneg_left hq (by linarith only [he]))
  obtain ⟨r,hr,hr',p,hp,hd⟩ := hi hl
  have hb' : B^2 ≤ 2*r^2 := by
    linarith only [hv,hu,hr',sq_nonneg r,mul_le_mul_of_nonneg_right he (sq_nonneg B)]
  exact round_block hc hr hb' p hp hd

theorem Band.cap_localize (w : Band m j ε) (peak : CapPeak δ)
    (he : ε ≤ δ) {n : ℕ} (a : Vec n)
    (ha : normSq a = 1) (hc : cap a (u m / M j)) (hv : M j ≤ moment a) :
    ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h := by
  have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr w.right.pos
  have hmj : (m:ℝ)+2 ≤ j := by exact_mod_cast w.order
  have hem : 2 ≤ ε*(m:ℝ) := by linarith only [w.span,hmj]
  have hm : 2 ≤ δ*(m:ℝ) := hem.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hd := w.pos.le.trans he
  apply peak a ha hc
  · refine w.cap_bound.trans ((div_le_iff₀ hj).mpr ?_)
    linarith only [hm,w.small,mul_le_mul_of_nonneg_left hmj hd,hd]
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (sq_nonneg _))
  apply le_trans _ ((odd_lower w.right).trans (show normalizedError (M j) ≤
      normalizedError (moment a) by unfold normalizedError; gcongr))
  have hs : (1-ε)*(j:ℝ) ≤ m-ε := by
    linarith only [mul_le_mul_of_nonneg_left w.span (by linarith only [w.small] : 0 ≤ 1-ε),
      mul_le_mul_of_nonneg_left hem w.pos.le,w.pos]
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos (M_pos w.right.pos)) hj,
    one_mul,← V]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (u m)),w.lower]

/-- C = max Λ 4. The last term controls Boolean probe slopes. -/
def allowedSpan (δ Λ : ℝ) :=
  let C := max Λ large
  min (min δ (1/1000)) (min (1/(48*C^2)) ((1-response C)/8))

theorem allowedSpan_pos (hd : 0 < δ) (Λ : ℝ) : 0 < allowedSpan δ Λ := by
  have hC := large_pos.trans_le (le_max_right Λ large)
  have hg := sub_pos.mpr (response_lt (max Λ large))
  unfold allowedSpan
  dsimp
  positivity

/-- j = m+2+2r may be used when 2+2r ≤ m * allowedSpan δ Λ. -/
theorem width_data_at (peak : CapPeak δ) (hd : 0 < δ) (hΛ : 1 ≤ Λ)
    (stop : Stop Λ) (ho : Odd m) (r : ℕ)
    (span : 2+2*(r:ℝ) ≤ allowedSpan δ Λ*m) :
    WidthData m (m+2+2*r) (allowedSpan δ Λ) Λ := by
  let C := max Λ large
  let ε := allowedSpan δ Λ
  have hC : 0 < C := large_pos.trans_le (le_max_right _ _)
  have he := allowedSpan_pos hd Λ
  have h₁ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ 1/1000 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : ε ≤ 1/(48*C^2) := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : ε ≤ (1-response C)/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hg : BandWindow ε Λ := by
    refine ⟨hΛ,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 48*C^2)).mp h₃
    · change ε ≤ 13/2*(1-response C)
      linarith only [h₄,response_lt C]
  have w := band_of_span ho he h₂ r (by push_cast; linarith only [span])
  exact ⟨w,hg,stop,w.cap_localize peak h₁⟩

theorem band_rigidity_of_cap_peak (hd : 0 < δ) (peak : CapPeak δ) : BandRigidity := by
  refine ⟨δ,hd,0,?_⟩
  intro m j ε _ he w
  exact w.cap_localize peak he

theorem rigidity_of_band (hr : BandRigidity) : Rigidity := by
  obtain ⟨η,hη,m₀,hl⟩ := hr
  let ε := min η (1/1000)
  have he : 0 < ε := lt_min hη (by norm_num)
  obtain ⟨m₁,hm₁⟩ := exists_nat_gt (2/ε)
  refine ⟨max m₀ m₁,?_⟩
  intro m hm ho
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm
  have hs := (div_le_iff₀ he).mp (hm₁.le.trans (Nat.cast_le.mpr hb))
  have w := band_of_span ho he (min_le_right _ _) 0 (by push_cast; linarith only [hs])
  intro n a
  exact hl ha (min_le_left _ _) w a

theorem envelopes_and_widths (hsum : YuComparison) (hd : 0 < δ) (peak : CapPeak δ) :
    Envelopes ∧ WidthExclusion ∧ ExactWidth := by
  have hr := band_rigidity_of_cap_peak hd peak
  exact ⟨reduction hsum (rigidity_of_band hr),width_reduction hsum hr,
    exact_width_reduction hsum hr⟩

/-- Both original envelopes at an individual odd width, including all
relaxed-function assertions and explicit errors. -/
theorem envelopes_at (peak : CapPeak δ) (hd : 0 < δ) (hΛ : 1 ≤ Λ)
    (stop : Stop Λ) (ho : Odd m) (hsize : 2 ≤ allowedSpan δ Λ*m) :
    (∀ b : ℝ, Kinterval m b → KClaim m b ∧
        |sSup (Kset b) - c₀*(1+b^2/4)| ≤ 9*b^4) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      (∀ t : ℝ, slope m θ t → FClaim m θ t) ∧
        |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) := by
  have d : WidthData m (m+2) (allowedSpan δ Λ) Λ :=
    width_data_at peak hd hΛ stop ho 0 (by simpa using hsize)
  have hl : Locate m := by
    intro n a ha hc hv
    obtain ⟨s,h,hn⟩ := d.localize a ha hc hv
    exact ⟨s,s.card,h,near_test ha hn,near_size ho ha hc hn⟩
  have hw : Window m Λ := by
    have hc : 4*allowedSpan δ Λ < 1-response (max Λ large) := by
      have h₀ : allowedSpan δ Λ ≤ (1-response (max Λ large))/8 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith only [h₀,response_lt (max Λ large)]
    refine ⟨hΛ,?_,?_,fun z hz => d.band.probe_small
      ((le_max_right _ _).trans (d.band.probe_large hc hz))⟩
    · apply le_of_mul_le_mul_right _ (allowedSpan_pos hd Λ)
      linarith only [d.window.size,hsize,mul_nonneg (sq_nonneg (max Λ large))
        (allowedSpan_pos hd Λ).le]
    · have he : 4*allowedSpan δ Λ < 1-response Λ := by
        linarith only [hc,response_increasing.monotone (le_max_left Λ large)]
      linarith only [hsize,mul_lt_mul_of_pos_left he (Nat.cast_pos.mpr ho.pos : (0:ℝ) < m)]
  exact ⟨fun _ hb => ⟨K_of_localization hl ho hw stop hb,K_error ho hl hb⟩,
    fun _ hb => ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hb.1) hb.2,
      fun _ ht => F_of_localization hl ho hw stop hb ht,F_error ho hl hb⟩⟩

end SmallCaps
