import SmallCaps.Comparison

noncomputable section
namespace SmallCaps
open Finset Real MeasureTheory Set

/-- Lemma 4 in the paper, with precisely the normalized positive-part tests. -/
def YuComparison : Prop :=
  ∃ t₀ : ℝ, ∀ {n : ℕ} (a : Vec n), normSq a = 1 → ∀ t ≥ t₀,
    E (fun x => max (lin a x - t) 0) < gaussian (fun z => max (z-t) 0)

theorem normal_call {t : ℝ} (ht : 0 ≤ t) :
    gaussian (fun z => max (z-t) 0) = φ t - t * ((1-response t)/2) := by
  have he : ∀ z ∉ Ioi t, max (z-t) 0 * φ z = 0 := by
    intro z hz
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hz)),zero_mul]
  unfold gaussian
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  have h : (∫ z in Ioi t, max (z-t) 0 * φ z) = ∫ z in Ioi t, z * φ z - t * φ z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hz).le),sub_mul]
  rw [h,integral_sub φ_first.integrableOn (φ_integrable.integrableOn.const_mul _),
    integral_const_mul,φ_first_tail,φ_tail ht]

theorem centered {n : ℕ} (a : Vec n) : E (lin a) = 0 := by
  have hc : ∀ i : Fin n, E (fun x : Cube n => X x i) = 0 := by
    intro i
    have h := E_pair i (fun x => X x i)
    simp [E,X_flip] at h
    simpa [E] using h
  unfold E lin
  rw [sum_comm, sum_div]
  apply sum_eq_zero
  intro i _
  rw [← mul_sum, mul_div_assoc]
  exact mul_eq_zero_of_right _ (hc i)

theorem E_const (n : ℕ) (c : ℝ) : E (fun _ : Cube n => c) = c := by
  simp [E,Cube]

theorem scaled_stop_at {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ {n : ℕ} (a : Vec n), normSq a = 1 → ∀ t ≥ Λ,
      E (fun x => max (lin a x - t) 0) < gaussian (fun z => max (z-t) 0)) :
    Stop Λ := by
  intro n a r c d ha hr hc hd
  let v : Vec n := fun i => (-sg d / r) * a i
  have hs : (-sg d)^2 = 1 := by unfold sg; split <;> norm_num
  have hv : normSq v = 1 := by
    simp only [v,normSq,mul_pow,← mul_sum,div_pow,hs]
    unfold normSq at ha
    rw [ha]
    field_simp
  have hc' := (le_div_iff₀ hr).mpr hc
  have ht := h v hv (c/r) hc'
  rw [normal_call (hΛ.trans hc')] at ht
  have hh : E (fun x => |d+lin a x|) ≤
      E (fun x => |d| + sg d * lin a x + (2*r) * max (lin v x - c/r) 0) := by
    apply E_le
    intro x
    have e : lin v x = (-sg d / r) * lin a x := by simp [lin,v,mul_sum,mul_assoc]
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (lin v x - c/r) 0) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (lin v x - c/r) 0) hr.le
    have hx : r*(lin v x - c/r) = -sg d * lin a x - c := by rw [e]; field_simp
    rw [hx] at h₁
    rw [abs_eq_max_neg]
    unfold sg at h₁ ⊢
    split at h₁ <;> rename_i hsg
    · rw [if_pos hsg,abs_of_nonneg hsg]
      rw [abs_of_nonneg hsg] at hd
      apply max_le <;> linarith only [h₁,h₂,hd]
    · rw [if_neg hsg,abs_of_neg (lt_of_not_ge hsg)]
      rw [abs_of_neg (lt_of_not_ge hsg)] at hd
      apply max_le <;> linarith only [h₁,h₂,hd]
  rw [E_add,E_add,E_const,E_mul,E_mul,centered] at hh
  have ht' := mul_lt_mul_of_pos_left ht hr
  have he : r * (φ (c/r) - c/r * ((1-response (c/r))/2)) =
      r * φ (c/r) - c * ((1-response (c/r))/2) := by field_simp
  rw [he] at ht'
  linarith only [ht',hh]

theorem scaled_stop (h : YuComparison) : ∃ Λ : ℝ, 1 ≤ Λ ∧ Stop Λ := by
  obtain ⟨t₀,h⟩ := h
  refine ⟨max 1 t₀, le_max_left _ _, scaled_stop_at (by simp) ?_⟩
  intro n a ha t ht
  exact h a ha t ((le_max_right _ _).trans ht)

end SmallCaps
