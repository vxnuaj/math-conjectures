import SmallCaps.BoundaryCompress

/-! Exact rational coefficients for the two pattern costs. -/
noncomputable section
namespace SmallCaps.Grid
open Real Finset
variable {n m : ℕ} {β : Fin n → ℕ} {w : Vec n} {γ : Fin m → ℕ} {v : Vec m}

def forceSq (β : Fin n → ℕ) := ∑ i, leverage (β i)^2

theorem forceSq_bound (β : Fin n → ℕ) (hw : normSq w ≤ 1) :
    linearTerm β w ^ 2 ≤ forceSq β := by
  apply (sum_mul_sq_le_sq_mul_sq univ (fun i => leverage (β i)) w).trans
  exact mul_le_of_le_one_right (by positivity) hw

theorem forceSq_large (hh : 0 < H β) : 36 ≤ forceSq β := by
  obtain ⟨w,hw,he⟩ := some_force hh
  have h := pow_le_pow_left₀ (by norm_num) he 2
  rw [sq_abs] at h
  exact (show (36:ℝ) ≤ 6^2 by norm_num).trans (h.trans (forceSq_bound _ hw.unit.le))

theorem forceSq_direction (hh : 0 < H β) :
    ∃ w : Vec n, Pattern β w ∧ linearTerm β w^2 = forceSq β := by
  let r := √(forceSq β)
  let w : Vec n := fun i => leverage (β i)/r
  have he := forceSq_large hh
  have hp : 0 < forceSq β := by linarith only [he]
  have hr : 0 < r := sqrt_pos.mpr hp
  have hs : r^2 = forceSq β := sq_sqrt hp.le
  have hn : normSq w = 1 := by
    rw [normSq]
    simp only [w,div_pow,← sum_div,hs]
    exact div_self hp.ne'
  have hl : linearTerm β w = r := by
    change ∑ i, leverage (β i)*(leverage (β i)/r) = r
    simp only [← mul_div_assoc,← sq,← sum_div]
    rw [div_eq_iff hr.ne',← sq]
    exact hs.symm
  refine ⟨w,⟨hh,hn,?_⟩,by rw [hl,hs]⟩
  rw [hl,abs_of_pos hr]
  nlinarith only [hr,hs,he]

def chargeQ (β : Fin n → ℕ) : ℚ := ∑ i, ((β i:ℚ)^4-(β i:ℚ)^2)

def forceQ (β : Fin n → ℕ) : ℚ := ∑ i, ((β i:ℚ)^3-β i)^2

abbrev QuoteQ := ℚ × ℚ × ℚ

def quoteAt (o : Bool) (c : QuoteQ) (h : ℝ) :=
  (c.1:ℝ) + (c.2.1:ℝ)*(if o then h^2 else |(c.2.2:ℝ)-h|)

def quoteQ (o : Bool) (β : Fin n → ℕ) : QuoteQ :=
  if o then (2/3*chargeQ β,1/(8*forceQ β),0)
  else (4/3*chargeQ β,1/supportQ β,chargeQ β^2)

theorem quote_odd (β : Fin n → ℕ) (h : ℝ) :
    quoteAt true (quoteQ true β) h = 2/3*H β+h^2/(8*forceSq β) := by
  simp [quoteAt,quoteQ,chargeQ,forceQ,H,excess,charge,forceSq,leverage,div_eq_mul_inv,mul_comm]

theorem quote_even (β : Fin n → ℕ) (h : ℝ) :
    quoteAt false (quoteQ false β) h = 4/3*H β+|H β^2-h|/(supportQ β:ℝ) := by
  simp [quoteAt,quoteQ,chargeQ,H,excess,charge,div_eq_mul_inv,mul_comm]

theorem quote_attained (hh : 0 < H β) (o : Bool) :
    ∃ w, Pattern β w ∧ ∀ h, tariff o β w h = quoteAt o (quoteQ o β) h := by
  cases o
  · obtain ⟨w,hw,he⟩ := supportQ_direction hh
    have hp := moment_lo hw.unit
    have hm : 0 < moment w := by linarith only [hp]
    have hd : 0 < (supportQ β:ℝ) := by linarith only [supportQ_large hh]
    refine ⟨w,hw,fun h => ?_⟩
    rw [quote_even,tariff,he]
    simp only [Bool.false_eq_true,if_false]
    field_simp
  obtain ⟨w,hw,he⟩ := forceSq_direction hh
  exact ⟨w,hw,fun h => by rw [quote_odd,tariff,he,if_pos rfl]⟩

theorem quote_dominates (hp : Pattern β w) (he : H γ = H β) (hl : linearTerm γ v = linearTerm β w)
    (hn : normSq v ≤ 1) (hm : moment v ≤ moment w) (o : Bool) (h : ℝ) :
    quoteAt o (quoteQ o γ) h ≤ tariff o β w h := by
  have hh : 0 < H γ := he.symm ▸ hp.pos
  cases o
  · rw [quote_even,he,tariff]
    simp only [Bool.false_eq_true,if_false]
    apply add_le_add le_rfl
    have hd : 0 < (supportQ γ:ℝ) := by linarith only [supportQ_large hh]
    rw [div_le_div_iff₀ hd (zero_lt_one.trans_le hp.force),← hl]
    have ht := (supportQ_bound γ v).trans (mul_le_mul_of_nonneg_left hm hd.le)
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (H β^2-h))]
  rw [quote_odd,he,tariff,if_pos rfl,← hl]
  have hz := hl.trans_ne hp.nonzero
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (forceSq_bound _ hn) (by norm_num)))

theorem Pattern.compress (hp : Pattern β w) (o : Bool) (h : ℝ) :
    ∃ (m : ℕ) (γ : Fin m → ℕ),
      (∀ i, 2 ≤ γ i) ∧ H γ = H β ∧ quoteAt o (quoteQ o γ) h ≤ tariff o β w h := by
  obtain ⟨m,γ,v,hg,hH,hL,hN,hM⟩ := strip β w
  have hm : moment v ≤ moment w := by simpa [shifted,moment] using hM 0
  exact ⟨m,γ,hg,hH,quote_dominates hp hH hL (hN.trans_eq hp.unit) hm o h⟩

end SmallCaps.Grid
