import SmallCaps.InverseLinear

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem Fit.err (H : Fit A o B d) (hr : 0 < r) (p : Fin n → ℤ) :
    phaseErrorSq A r p = normSq (dev d p (B/r)) := by
  rw [phaseErrorSq,sum_div,normSq]
  apply sum_congr rfl
  intro i _
  rw [← H.scaled,← div_pow,dev]
  congr 1
  field_simp

theorem Fit.err' (H : Fit A o B d) (ha : 0 < a) (p : Fin n → ℤ) :
    phaseErrorSq A (B/a) p = normSq (dev d p a) := by
  have hb := H.row.pos
  rw [H.err (by positivity),show B/(B/a)=a by field_simp]

theorem Fit.ratio (H : Fit A o B d) : 1 ≤ fourth A/B^2 ∧ fourth A/B^2 ≤ 1+4*B^2 := by
  have hb := H.row.pos
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [H.mass.1,H.mass.2.1]

theorem Fit.ratio_close (H : Fit A o B d) (ha : 0 < a) (hu : a ≤ 2) :
    |fourth A/(B/a)^2-1| ≤ 3*|a-1|+16*B^2 := by
  have hb := H.row.pos
  have he : fourth A/(B/a)^2-1 = (a-1)*(a+1)+(fourth A/B^2-1)*a^2 := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < a+1 by positivity),
    abs_of_nonneg (sub_nonneg.mpr H.ratio.1),abs_of_nonneg (sq_nonneg a)]
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (a-1)),
    mul_le_mul (by linarith only [H.ratio.2] : fourth A/B^2-1 ≤ 4*B^2)
      (pow_le_pow_left₀ ha.le hu 2) (sq_nonneg a) (by positivity)]

theorem Fit.ratio_cost (H : Fit A o B d) (hr : 0 < r) :
    |B/r-1| ≤ |fourth A/r^2-1|+4*B^2 := by
  have hb := H.row.pos
  have ha : 0 < B/r := by positivity
  have h1 : (B/r)^2 ≤ fourth A/r^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right H.mass.1 (sq_nonneg _)
  rw [abs_le]
  constructor
  · by_cases h : 1 ≤ B/r
    · linarith only [h,abs_nonneg (fourth A/r^2-1),sq_nonneg B]
    have he : fourth A/r^2 = fourth A/B^2*(B/r)^2 := by field_simp
    have h2 := mul_le_of_le_one_right (sub_nonneg.mpr H.ratio.1) (pow_le_one₀ ha.le (le_of_not_ge h) (n := 2))
    linarith only [he,h2,H.ratio.2,mul_le_of_le_one_right ha.le (le_of_not_ge h),
      neg_le_abs (fourth A/r^2-1)]
  linarith only [h1,sq_nonneg (B/r-1),le_abs_self (fourth A/r^2-1),abs_nonneg (fourth A/r^2-1),
    sq_nonneg B]


theorem Fit.cost (H : Fit A o B d) (h : Located o d p a B) :
    phaseCost o A (B/a) p ≤ 2000000000000*loss o d B := by
  have ha : 0 < a := by linarith only [h.bounds.1]
  have he := H.ratio_close ha h.bounds.2
  have hb := H.row.paid o
  have hr := mul_le_of_le_one_right H.row.pos.le H.row.one
  rw [phaseCost,H.err' ha]
  cases o
  · simp only [Bool.false_eq_true,if_false]
    linarith only [he,hb,hr,h.shift,h.linear H.row,H.row.pos]
  simp only [if_true]
  linarith only [he,hb,hr,h.shift,h.res,H.row.pos]


theorem phase_nonneg (A : Vec n) (r : ℝ) (p : Fin n → ℤ) (o : Bool) :
    |fourth A/r^2-1| ≤ phaseCost o A r p := by
  unfold phaseCost phaseErrorSq
  split <;> exact le_add_of_nonneg_right (by positivity)

theorem Fit.simple (H : Fit A o B d) :
    ∃ p : Fin n → ℤ, phaseParity o p ∧ phaseCost o A 1 p ≤ 5 := by
  have hn := H.unit
  have hex : ∃ i, A i ≠ 0 := by
    by_contra! he
    simp [normSq,he] at hn
  obtain ⟨i,_⟩ := hex
  have hp : ∃ p : Fin n → ℤ, phaseParity o p ∧ (∑ i, (p i:ℝ)^2) ≤ 1 := by
    cases o
    · exact ⟨fun _ => 0,by simp [phaseParity],by simp⟩
    refine ⟨fun j => if j=i then 1 else 0,?_,?_⟩ <;> simp [phaseParity]
  obtain ⟨p,hp,he⟩ := hp
  refine ⟨p,hp,?_⟩
  have hq : |fourth A/1^2-1| ≤ 1 := by
    rw [abs_le]
    have hb := pow_le_one₀ H.row.pos.le H.row.one (n := 2)
    constructor <;> linarith only [hb,H.mass.2.2,fourth_pos H.unit]
  have hs : phaseErrorSq A 1 p ≤ 4 := by
    simp only [phaseErrorSq,one_mul,one_pow,div_one]
    have h1 : (∑ j, (|A j|-(p j:ℝ))^2) ≤ 2*normSq A + 2*(∑ j, (p j:ℝ)^2) := by
      rw [normSq,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      linarith only [sq_abs (A j),sq_nonneg (|A j|+(p j:ℝ))]
    linarith only [h1,hn,he]
  have hs' : √(phaseErrorSq A 1 p) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs]⟩
  unfold phaseCost
  split <;> linarith only [hq,hs,hs']

end SmallCaps.QI

