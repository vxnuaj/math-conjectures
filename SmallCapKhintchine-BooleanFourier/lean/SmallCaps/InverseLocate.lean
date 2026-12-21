import SmallCaps.InverseHeight

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem close_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 1/2 ≤ y)
    (he : y ≤ exp (-x)) : x ≤ 2*(1-y) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp x) (by linarith : 0 ≤ y)
  linarith only [h,he,mul_le_mul_of_nonneg_right hy hx]

theorem close_weight (hw : 1/2 ≤ weight (offset a)) :
    |a-1| ≤ 1-weight (offset a) := by
  have he : 0 ≤ tent (1/4) (offset a) := by
    unfold weight at hw
    rcases le_max_iff.mp hw with h|h <;> linarith
  rw [weight,max_eq_right he,tent,offset,abs_mul,abs_of_pos pi_pos]
  linarith only [mul_le_mul_of_nonneg_right pi_gt_three.le (abs_nonneg (a-1)),abs_nonneg (a-1)]

structure Located (o : Bool) (d : Vec n) (p : Fin n → ℤ) (a B : ℝ) : Prop where
  good : phaseParity o p
  perp : orth d (dev d p a)
  shift : |a-1| ≤ 100000000000*loss o d B
  res : normSq (dev d p a) ≤ 100000000000*loss o d B
  small : loss o d B ≤ 1/100000000000000

theorem Located.bounds (h : Located o d p a B) : 1/2 ≤ a ∧ a ≤ 2 := by
  have he := abs_le.mp h.shift
  constructor <;> linarith only [he.1,he.2,h.small]

theorem Located.tiny (h : Located o d p a B) : √(normSq (dev d p a)) ≤ 1/10 :=
  sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.res,h.small]⟩


theorem Row.locate (H : Row d B) (hs : loss o d B ≤ 1/100000000000000) :
    ∃ a p, Located o d p a B := by
  obtain ⟨z,p,h⟩ := anchor d
  let a := slope d p B
  have he : orth d (dev d p a) := H.project p
  have hb := h.bound H he o
  obtain ⟨_,hh,hw,_⟩ := score_bounds o d p a
  obtain ⟨_,hp,hx⟩ := height_bounds o d p a
  have hs' : 9/10 ≤ score o d p a := by linarith only [hb,hs]
  refine ⟨a,p,?_,he,?_,?_,hs⟩
  · by_contra hn
    rw [penalty,if_neg hn] at hp
    linarith only [hp,hh,hs']
  · linarith only [hb,hw,close_weight (show 1/2 ≤ weight (offset a) by linarith only [hw,hs'])]
  have h1 := nn (dev d p a)
  have h2 := close_loss (by positivity) (by linarith only [hs'] : 1/2 ≤ score o d p a) (hh.trans hx)
  linarith only [h2,hb,h1,mul_le_mul_of_nonneg_right
    (show 9 ≤ π^2 by nlinarith [pi_gt_three]) h1]

end SmallCaps.QI

