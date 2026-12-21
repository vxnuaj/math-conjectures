import SmallCaps.PhaseProduct

noncomputable section
namespace SmallCaps
open Real MeasureTheory Finset
variable {n k : ℕ} {a : Vec n} {B δ t : ℝ}

/-! A Gaussian integral after rounding each phase to 0 or π. -/

theorem shifted_gauss_integral (hb : 0 < B) (c : ℝ) :
    (∫ t in -rim..rim, exp (-(1/(2*B^2)) * (t+c)^2)) ≤ π*√(2/π)*B := by
  have hi := (integrable_exp_neg_mul_sq (show 0 < 1/(2*B^2) by positivity)).comp_add_right c
  rw [intervalIntegral.integral_of_le (neg_le_self rim_pos.le)]
  apply le_trans (setIntegral_le_integral hi (Filter.Eventually.of_forall
    (fun t => (exp_pos _).le))) (le_of_eq _)
  rw [integral_add_right_eq_self (fun t => exp (-(1/(2*B^2)) * t^2)), integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp

def phaseFactor (a : Vec n) (s : Finset (Fin n)) :=
  parityPenalty s.card * exp (-(π^2 * (s.card-mass s a^2) / 2))

theorem phaseFactor_pos (a : Vec n) (s : Finset (Fin n)) : 0 < phaseFactor a s :=
  mul_pos (parityPenalty_pos _) (exp_pos _)

theorem peak_gauss (ha : normSq a = 1) (hc : cap a B) (ht : t ∈ Set.Icc (-rim) rim) :
    let s := phaseSet (capScale a B)
    (-(cos (5*t) * cubeCos (capScale a B) (π+t))) ≤
      phaseFactor a s * exp (-(1/(2*B^2)) * (t + (π - π*mass s a*B))^2) := by
  have hb := cap_positive ha hc
  have h := phaseError_estimate (capScale_cap hc hb) ht
  rw [phaseError_energy ha hb] at h
  dsimp only at h ⊢
  rw [← mul_neg]
  apply le_trans (mul_le_mul_of_nonneg_left h (window_nonneg ht))
  apply le_trans (mul_le_of_le_one_left (mul_nonneg (parityPenalty_pos _).le
    (exp_pos _).le) (cos_le_one _))
  rw [phaseFactor,mul_assoc,← exp_add]
  apply le_of_eq
  congr 2
  field_simp
  ring

theorem peak_upper (ha : normSq a = 1) (hc : cap a B) :
    -windowIntegral (capScale a B) π ≤
      π*√(2/π)*B * phaseFactor a (phaseSet (capScale a B)) := by
  let s := phaseSet (capScale a B)
  let c := π-π*mass s a*B
  rw [windowIntegral,← intervalIntegral.integral_neg]
  apply le_trans (intervalIntegral.integral_mono_on (neg_le_self rim_pos.le) _
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => peak_gauss ha hc ht))
  · rw [intervalIntegral.integral_const_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (shifted_gauss_integral (cap_positive ha hc) c)
      (phaseFactor_pos _ _).le
  · apply Continuous.intervalIntegrable
    have h := cubeCos_cont (capScale a B)
    fun_prop

theorem phaseFactor_ge (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/16) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    1-318*δ ≤ phaseFactor a (phaseSet (capScale a B)) := by
  have hB := cap_positive ha hc
  exact le_of_mul_le_mul_left ((peak_lower ha hc hb hu hv).trans (peak_upper ha hc))
    (by positivity)


theorem phaseFactor_limit {s : Finset (Fin n)} (ha : normSq a = 1)
    (h : 1-318*δ ≤ phaseFactor a s) (hu : δ ≤ 1/14000) {K : ℝ}
    (hk : 0 < K) (hlim : 318/K ≤ (1-318*δ)*((3.14:ℝ)^2/2)) :
    Odd s.card ∧ s.card - mass s a^2 ≤ K*δ := by
  let d : ℝ := s.card - mass s a^2
  have hd : 0 ≤ d := sub_nonneg.mpr (active_norm s ha)
  unfold phaseFactor at h
  have h₁ : (1-318*δ)*exp (π^2 * d / 2) ≤ parityPenalty s.card := by
    rw [exp_neg,← div_eq_mul_inv] at h
    exact (le_div_iff₀ (exp_pos _)).mp h
  have hs := (mul_le_mul_of_nonneg_left (add_one_le_exp (π^2*d/2))
    (show 0 ≤ 1-318*δ by linarith only [hu])).trans h₁
  have h₂ : (1-318*δ)*(π^2/2) ≥ 318/K := by
    apply hlim.trans
    have hp : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [pi_gt_d2]) _
    exact mul_le_mul_of_nonneg_left (by linarith only [hp]) (by linarith only [hu])
  have h₃ : 1-318*δ + (318/K)*d ≤ parityPenalty s.card := by
    linarith only [hs,mul_le_mul_of_nonneg_right h₂ hd]
  constructor
  · by_contra h'
    rw [parityPenalty,if_neg h'] at h₃
    linarith only [hu,h₃, mul_nonneg (by positivity : 0 ≤ 318/K) hd]
  change d ≤ K*δ
  have he : 318/K*d ≤ 318*δ := by linarith only [parityPenalty_le s.card,h₃]
  field_simp at he
  linarith only [he]

theorem phaseFactor_geometry {s : Finset (Fin n)} (ha : normSq a = 1)
    (h : 1-318*δ ≤ phaseFactor a s) (hu : δ ≤ 1/100000) :
    Odd s.card ∧ s.card - mass s a^2 ≤ 65*δ := by
  exact phaseFactor_limit ha h (by linarith) (by norm_num) (by linarith only [hu])

theorem rounded_cap_geometry (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/100000) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    let s := phaseSet (capScale a B)
    Odd s.card ∧ s.card - mass s a^2 ≤ 65*δ :=
  phaseFactor_geometry ha (phaseFactor_ge ha hc hb (by linarith) hv) hu

theorem projected_limit {s : Finset (Fin n)} (ha : normSq a = 1) (ho : Odd s.card)
    {x y : ℝ} (h : s.card - mass s a^2 ≤ x) (hx : 0 ≤ x) (hu : x < 1)
    (hy : 0 ≤ y) (hl : x ≤ y*(1-x)) :
    let r := mass s a / s.card
    0 < r ∧ mass s a = s.card*r ∧ normSq (remainder a s r) ≤ y*r^2 := by
  have hk : 1 ≤ (s.card:ℝ) := by exact_mod_cast ho.pos
  have hk' : 0 < (s.card:ℝ) := by linarith only [hk]
  have hm : 0 ≤ mass s a := by unfold mass; positivity
  have hp : 0 < mass s a := by
    by_contra! he
    rw [he.antisymm hm] at h
    linarith only [hk,hu,h]
  let r := mass s a / s.card
  have hr : mass s a = s.card*r := (mul_div_cancel₀ _ hk'.ne').symm
  have he : normSq (remainder a s r) = 1 - s.card*r^2 := by
    have e := scaled_residual_energy ha s 1 r
    rw [hr] at e
    simp only [mul_one] at e
    unfold normSq remainder
    rw [e]
    ring
  refine ⟨div_pos hp hk',hr,?_⟩
  rw [hr,mul_pow] at h
  change normSq (remainder a s r) ≤ y*r^2
  rw [he]
  have h₁ : 1 - s.card*r^2 ≤ x := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [h,mul_le_mul_of_nonneg_left hk hx]
  apply le_of_mul_le_mul_left _ hk'
  linarith only [h,mul_le_mul_of_nonneg_left h₁ hy,hl]

theorem projected_error {s : Finset (Fin n)} (ha : normSq a = 1) (ho : Odd s.card)
    (h : s.card - mass s a^2 ≤ 65*δ) (hδ : 0 ≤ δ) (hu : δ ≤ 1/100000) :
    let r := mass s a / s.card
    0 < r ∧ mass s a = s.card*r ∧ normSq (remainder a s r) ≤ 66*δ*r^2 := by
  exact projected_limit ha ho h (by positivity) (by linarith only [hu]) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right hu hδ,hδ])

theorem cap_stability (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/100000) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    let s := phaseSet (capScale a B)
    let r := mass s a / s.card
    Odd s.card ∧ 0 < r ∧ mass s a = s.card*r ∧
      normSq (remainder a s r) ≤ 66*δ*r^2 := by
  obtain ⟨ho,h⟩ := rounded_cap_geometry ha hc hb hu hv
  exact ⟨ho,projected_error ha ho h ((sq_nonneg _).trans hb) hu⟩

theorem cap_stability_wide (ha : normSq a = 1) (hc : cap a B) (hb : B^2 ≤ δ)
    (hu : δ ≤ 1/14000) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    let s := phaseSet (capScale a B)
    let r := mass s a / s.card
    Odd s.card ∧ 0 < r ∧ mass s a = s.card*r ∧
      normSq (remainder a s r) ≤ 68*δ*r^2 := by
  obtain ⟨ho,h⟩ := phaseFactor_limit ha (phaseFactor_ge ha hc hb (by linarith) hv)
    hu (K:=67) (by norm_num) (by linarith only [hu])
  have hδ := (sq_nonneg B).trans hb
  exact ⟨ho,projected_limit ha ho h (by positivity) (by linarith only [hu]) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right hu hδ,hδ])⟩

/-- The original research target, including the older smaller radius. -/
theorem capPeak_initial (hu : δ ≤ 1/6600000) (ha : normSq a = 1)
    (hc : cap a B) (hb : B^2 ≤ δ) (hv : (1-δ)*B^2 ≤ normalizedError (moment a)) :
    ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h ∧ 100000 * normSq (remainder a s h) ≤ h^2 := by
  obtain ⟨ho,hp,he,hr⟩ := cap_stability ha hc hb (by linarith) hv
  refine ⟨_,_,⟨ho,hp,he,?_⟩,?_⟩ <;>
    linarith only [hr,mul_le_mul_of_nonneg_right hu (sq_nonneg
      (mass (phaseSet (capScale a B)) a / (phaseSet (capScale a B)).card)),
      sq_nonneg (mass (phaseSet (capScale a B)) a / (phaseSet (capScale a B)).card)]

theorem capPeak_of_small (hu : δ ≤ 1/14000) : CapPeak δ := by
  intro n a B ha hc hb hv
  obtain ⟨ho,hp,he,hr⟩ := cap_stability_wide ha hc hb (by linarith) hv
  refine ⟨_,_,ho,hp,he,?_⟩
  linarith only [hr,mul_le_mul_of_nonneg_right hu (sq_nonneg
    (mass (phaseSet (capScale a B)) a / (phaseSet (capScale a B)).card)),
    sq_nonneg (mass (phaseSet (capScale a B)) a / (phaseSet (capScale a B)).card)]

theorem capPeak : CapPeak (1/10000000) := capPeak_of_small (by norm_num)

theorem band_rigidity : BandRigidity := band_rigidity_of_cap_peak (by norm_num) capPeak

theorem rigidity : Rigidity := rigidity_of_band band_rigidity

end SmallCaps

