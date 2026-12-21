import SmallCaps.InversePeak

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def dev (d : Vec n) (p : Fin n → ℤ) (a : ℝ) : Vec n := fun i => a*d i-p i
def slope (d : Vec n) (p : Fin n → ℤ) (B : ℝ) := B^2*∑ i, d i*(p i:ℝ)
def offset (a : ℝ) := π*(a-1)
def errors (d : Vec n) (p : Fin n → ℤ) (t : ℝ) : Vec n := fun i => d i*(π+t)-(p i:ℝ)*π
def orth (d e : Vec n) := ∑ i, d i*e i = 0

theorem nn (e : Vec n) : 0 ≤ normSq e := by unfold normSq; positivity

theorem Row.project (H : Row d B) (p : Fin n → ℤ) :
    orth d (dev d p (slope d p B)) := by
  unfold orth dev
  simp_rw [mul_sub,show ∀ x y : ℝ, x*(y*x) = y*x^2 by intros; ring,sum_sub_distrib,← mul_sum]
  rw [← normSq,slope,mul_right_comm,H.unit,one_mul,sub_self]

theorem Row.pythagoras (H : Row d B) (he : orth d e) (t u : ℝ) :
    normSq (fun i => d i*t+u*e i) = (t/B)^2 + u^2*normSq e := by
  rw [div_pow,show t^2/B^2=normSq d*t^2 by rw [H.mass]; ring]
  have he' (i : Fin n) :
      (d i*t+u*e i)^2 = d i^2*t^2 + (2*t*u)*(d i*e i) + u^2*e i^2 := by ring
  unfold normSq
  simp_rw [he',sum_add_distrib,← sum_mul,← mul_sum,show ∑ i, d i*e i = 0 from he,mul_zero,add_zero]

theorem Row.error_energy (H : Row d B) (he : orth d (dev d p a)) (t : ℝ) :
    normSq (errors d p t) = ((t-offset a)/B)^2 + π^2*normSq (dev d p a) := by
  rw [← H.pythagoras he]
  congr 1
  funext i
  unfold errors offset dev
  ring

theorem grid_sign (p : Fin n → ℤ) (S : Finset (Fin n)) :
    (∏ i ∈ S, (-1:ℝ)^(p i)) = (-1:ℝ)^(∑ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ (by norm_num)]

theorem grid_cos (d : Vec n) (p : Fin n → ℤ) (t : ℝ) :
    cubeCos d (π+t) = (-1:ℝ)^(∑ i,p i) * ∏ i, cos (errors d p t i) := by
  rw [signed_prod,← grid_sign,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← cos_add_int_mul_pi,errors,sub_add_cancel]

theorem parity_right (hp : phaseParity o p) : (-1:ℝ)^(∑ i,p i) = sign o := by
  cases o
  · exact (show Even (∑ i,p i) from hp).neg_one_zpow
  exact (show Odd (∑ i,p i) from hp).neg_one_zpow

theorem parity_wrong (hp : ¬phaseParity o p) : (-1:ℝ)^(∑ i,p i) = -sign o := by
  cases o
  · exact (Int.not_even_iff_odd.mp (show ¬Even (∑ i,p i) from hp)).neg_one_zpow
  rw [(Int.not_odd_iff_even.mp (show ¬Odd (∑ i,p i) from hp)).neg_one_zpow]
  simp [sign]

open scoped Classical in
def penalty (o : Bool) (p : Fin n → ℤ) : ℝ := if phaseParity o p then 1 else 4/5

theorem penalty_bounds (o : Bool) (p : Fin n → ℤ) :
    0 ≤ penalty o p ∧ penalty o p ≤ 1 := by unfold penalty; split <;> norm_num

theorem Anchor.signed (h : Anchor d z p) (H : Row d B) (hh : |t-z| ≤ √B/20) (o : Bool) :
    sign o*cubeCos d (π+t) ≤ penalty o p * exp (-(normSq (errors d p t)/2)) := by
  have hb : ∀ i, |errors d p t i| ≤ 11*π/20 := h.near_bound H hh
  rw [grid_cos,← mul_assoc,penalty]
  split
  · rename_i hp
    rw [parity_right hp,← sq,sign_sq,one_mul,one_mul]
    exact phase_prod_upper _ hb
  rename_i hp
  rw [parity_wrong hp,mul_neg,← sq,sign_sq,neg_one_mul]
  exact phase_prod_lower _ hb

end SmallCaps.QI

