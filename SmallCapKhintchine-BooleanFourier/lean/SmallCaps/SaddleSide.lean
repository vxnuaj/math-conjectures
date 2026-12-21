import SmallCaps.SaddleCell

noncomputable section
namespace SmallCaps.Tilt
open Real Finset MeasureTheory
variable {n : ℕ} {a : Vec n} {t v x b r z : ℝ}

variable {C : ℝ}
open Filter Topology

/-! Bound the sum of the two shifted weights before integrating. -/

def reserve (k : ℕ) : ℝ := if k=0 then 6 else 1/(k:ℝ) + 1/(k+1)

theorem reserve_nonneg (k : ℕ) : 0 ≤ reserve k := by unfold reserve; split <;> positivity

theorem half_sum (k : ℕ) :
    1/((k:ℝ)+1/2)^2 + 1/((k:ℝ)+3/2)^2 ≤ reserve k - reserve (k+1) := by
  rcases k.eq_zero_or_pos with h|h
  · subst k
    norm_num [reserve]
  simp only [reserve,if_neg h.ne',if_neg (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one]
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr h
  have he (y : ℝ) (hy : 0 < y) : 1/(y+1/2)^2 ≤ 1/y - 1/(y+1) := by
    field_simp
    linarith
  linarith only [he k hp, show 1/((k:ℝ)+3/2)^2 ≤ 1/((k:ℝ)+1)-1/((k:ℝ)+1+1) from
    by rw [show (k:ℝ)+3/2 = k+1+1/2 by ring]; exact he _ (by positivity)]

theorem paired_fraction {s y : ℝ} (hs : 1 ≤ s) (hy : |y| ≤ 1/2) :
    1/(y+s)^2 + 1/(y-s)^2 ≤ 1/(s-1/2)^2 + 1/(s+1/2)^2 := by
  have he (u : ℝ) (hu : |u| ≤ 1/2) :
      1/(u+s)^2 + 1/(u-s)^2 = 2*(s^2+u^2)/(s^2-u^2)^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    have h₃ : 0 < u+s := by linarith
    have h₄ : u-s < 0 := by linarith
    have h₅ : 0 < s^2-u^2 := by nlinarith
    field_simp [h₄.ne]
    ring
  have hu := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hu
  have h := he (1/2) (by norm_num)
  rw [show (1:ℝ)/2-s = -(s-1/2) by ring,neg_sq,add_comm ((1:ℝ)/2) s,add_comm] at h
  rw [he y hy,h]
  have hp : 0 < s^2-(1/2:ℝ)^2 := by nlinarith only [hs]
  gcongr

theorem side_pair (ht : 0 < t) (hb : 0 < b) (k : ℕ)
    (hv : v ∈ Set.Icc (-edge b 0) (edge b 0)) :
    ‖weight t (v+((k:ℝ)+1)*π/b)‖ + ‖weight t (v-((k:ℝ)+1)*π/b)‖ ≤
      (t*b)^2/π^2 * (reserve k - reserve (k+1)) := by
  let s := (k:ℝ)+1
  let y := v*b/π
  have hy : |y| ≤ 1/2 := by
    unfold y
    rw [abs_div,abs_of_pos pi_pos,abs_mul,abs_of_pos hb,
      div_le_iff₀ pi_pos,← le_div_iff₀ hb]
    simpa [edge] using abs_le.mpr hv
  have hs : 1 ≤ s := by unfold s; simp
  have h (u : ℝ) (hu : u ≠ 0) :
      ‖weight t (u*π/b)‖ ≤ (t*b)^2/π^2 * (1/u^2) := by
    rw [weight_norm]
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (u*π/b)^2)
      (le_add_of_nonneg_left (sq_nonneg t))).trans
    exact le_of_eq (by field_simp)
  have h₁ : y+s ≠ 0 := by linarith only [hs,(abs_le.mp hy).1]
  have h₂ : y-s ≠ 0 := by linarith only [hs,(abs_le.mp hy).2]
  rw [show v+((k:ℝ)+1)*π/b = (y+s)*π/b by unfold y s; field_simp,
      show v-((k:ℝ)+1)*π/b = (y-s)*π/b by unfold y s; field_simp]
  apply (add_le_add (h _ h₁) (h _ h₂)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (paired_fraction hs hy).trans
  rw [show s-1/2 = k+1/2 by unfold s; ring, show s+1/2 = k+3/2 by unfold s; ring]
  exact half_sum k

def wave (C t b v : ℝ) := ‖weight t v‖ * cell C b v
theorem wave_cont (ht : 0 < t) (C b : ℝ) : Continuous (wave C t b) := by
  have hw := weight_cont ht
  unfold wave cell bell squeeze
  fun_prop

theorem wave_nonneg (C t b v : ℝ) : 0 ≤ wave C t b v :=
  mul_nonneg (norm_nonneg _) (bell_pos _).le

theorem wave_int (ht : 0 < t) (C b : ℝ) : Integrable (wave C t b) := by
  apply (weight_integrable ht).mono' (wave_cont ht C b).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  rw [Real.norm_eq_abs,abs_of_nonneg (wave_nonneg _ _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bell_le _)

theorem cell_shift (hb : 0 < b) (C v : ℝ) (j : ℕ) :
    cell C b (v+j*π/b) = cell C b v := by
  simp only [cell,bell,squeeze,mul_add,mul_div_cancel₀ _ hb.ne',sin_add_nat_mul_pi,
    div_pow,mul_pow]
  rw [← pow_mul, mul_comm (j:ℕ) 2,pow_mul]
  norm_num

theorem cell_unshift (hb : 0 < b) (C v : ℝ) (j : ℕ) :
    cell C b (v-j*π/b) = cell C b v := by
  simpa using (cell_shift hb C (v-j*π/b) j).symm

def expense (C b : ℝ) := C + 2*b^2*C^3

theorem unweighted_cell (hb : 0 < b) (hC : 1 ≤ C) :
    (∫ v in -edge b 0..edge b 0, cell C b v) ≤ expense C b * mass0 := by
  have h := cell_integral hb hC (fun _ => 1) continuous_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (by simpa using bell_integrable)
  simp only [one_mul,bell_integral] at h
  exact h.trans (le_of_eq (by unfold expense; ring))

theorem weighted_cell (ht : 0 < t) (hb : 0 < b) (hC : 1 ≤ C) :
    (∫ v in -edge b 0..edge b 0, wave C t b v) ≤ modMass t + (expense C b-1)*mass0 := by
  have hm (u v : ℝ) (h : |u| ≤ |v|) : ‖weight t v‖ ≤ ‖weight t u‖ := by
    rw [weight_norm,weight_norm]
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hh
    gcongr
  have h := cell_integral hb hC (fun v => ‖weight t v‖) (weight_cont ht).norm
    (fun _ => norm_nonneg _) (weight_le ht) hm (modBell_int ht)
  apply h.trans
  change C * modMass t + _ ≤ _
  unfold expense
  linarith only [mul_le_mul_of_nonneg_left (modMass_upper ht) (sub_nonneg.mpr hC)]

end SmallCaps.Tilt
