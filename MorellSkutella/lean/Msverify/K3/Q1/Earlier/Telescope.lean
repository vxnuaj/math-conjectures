/-
Q1-13b. Scalar inequality in the original units, with the actual
ceiling, plus the surviving local statements of Core §12.
-/
import Msverify.Foundations.WindowAlgebra

namespace Msverify.K3.Q1.Earlier
noncomputable section

namespace Arc
open FoundationWindow

variable {c a b u v z : ℝ} {k : ℤ}

/-- a and b are the unscaled residuals, u and v path fractions,
z the third mass. k is the actual positive undiscounted count. -/
structure Input (c a b u v z : ℝ) (k : ℤ) : Prop where
  hb : 0 < b
  hab : b ≤ a
  ha : a < c
  hu : 0 ≤ u
  hu' : u ≤ 1
  hv : 0 ≤ v
  hv' : v ≤ 1
  hz : 0 ≤ z
  hz' : z ≤ c
  count : lowerCount 1 c a b u v z = k
  pos : 0 < k

def proposed (c b z : ℝ) (k : ℤ) := k*c+b*(k*c-z)/c

def Unrestricted :=
  ∀ c a b u v z k, Input c a b u v z k → proposed c b z k ≤ total 1 c a b u v z

theorem bad :
    Input 1 (2/5) (2/5) (9/10) (9/10) 0 2 ∧
    lower (2/5) (2/5) (9/10) (9/10) = 8/25 ∧
    total 1 1 (2/5) (2/5) (9/10) (9/10) 0 = 63/25 ∧
    proposed 1 (2/5) 0 2 = 14/5 ∧
    total 1 1 (2/5) (2/5) (9/10) (9/10) 0 < proposed 1 (2/5) 0 2 := by
  refine ⟨?_,?_⟩
  · constructor <;> norm_num [lowerCount,rounded,lower]
  norm_num [lower,total,proposed]

theorem unrestricted_false : ¬ Unrestricted := by
  intro h
  exact bad.2.2.2.2.not_ge (h _ _ _ _ _ _ _ bad.1)

theorem tight :
    Input 1 (2/5) (2/5) 1 1 0 2 ∧
    total 1 1 (2/5) (2/5) 1 1 0 = proposed 1 (2/5) 0 2 := by
  constructor
  · constructor <;> norm_num [lowerCount,rounded,lower]
  norm_num [total,proposed]

namespace Input
variable (h : Input c a b u v z k)
include h

theorem hc : 0 < c := (h.hb.trans_le h.hab).trans h.ha

theorem strict : k*c < rounded 1 c u v z + lower a b u v := by
  have hs : lowerCount 1 c a b u v z ≠ 0 := by rw [h.count]; exact h.pos.ne'
  have hr := (lowerCount_support_bounds (h.hb.le.trans h.hab) h.hb.le
    h.hu h.hu' h.hv h.hc hs).1
  rw [h.count] at hr
  exact (lt_div_iff₀ h.hc).mp hr

theorem lower_le_b : lower a b u v ≤ b :=
  (lower_le (h.hb.le.trans h.hab) h.hb.le h.hu' h.hv).trans
    (by simpa using mul_le_mul_of_nonneg_left h.hv' h.hb.le)

theorem range_and_third : k ≤ 3 ∧ (k = 3 → c-b < z) := by
  have hh := h.strict
  unfold rounded at hh
  have he := h.lower_le_b
  have ht : (k : ℝ)*c < 2*c+z+b := by
    linarith [mul_le_mul_of_nonneg_left h.hu' h.hc.le,mul_le_mul_of_nonneg_left h.hv' h.hc.le]
  constructor
  · by_contra! hk
    have hi : (4 : ℝ) ≤ k := by exact_mod_cast (show (4 : ℤ) ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hi h.hc.le,h.hab,h.ha,h.hz']
  rintro rfl
  norm_num at ht
  linarith

/-- What survives of the direct estimate with its loss retained. -/
theorem with_loss :
    proposed c b z k - lower a b u v*(1+b/c) < total 1 c a b u v z := by
  have hp := h.hc
  have hi := h.strict
  have hj := mul_lt_mul_of_pos_left hi h.hb
  have hx := mul_lt_mul_of_pos_left hi hp
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.hab h.hu) hp.le
  unfold proposed total
  unfold rounded at hj hx
  field_simp
  linarith only [hj,hx,hm]

theorem positive_lower (he : 0 < lower a b u v) :
    k*c+a < total 1 c a b u v z := by
  have hs := h.strict
  have hi : 0 < b*v-a*(1-u) := by simpa [lower] using he
  rw [lower,max_eq_left hi.le] at hs
  unfold total
  unfold rounded at hs
  linarith

theorem fixed :
    k*c+min a (b*(k*c-z)/c) < total 1 c a b u v z := by
  rcases (lower_nonneg (rho1 := a) (rho2 := b) (p1 := u) (p2 := v)).eq_or_lt with he | he
  · have hp := h.with_loss
    rw [← he,zero_mul,sub_zero,proposed] at hp
    exact lt_of_le_of_lt (add_le_add_right (min_le_right _ _) _) hp
  exact lt_of_le_of_lt (add_le_add_right (min_le_left _ _) _) (h.positive_lower he)

theorem restricted (hr : lower a b u v = 0 ∨ k*c-z ≤ c) :
    proposed c b z k < total 1 c a b u v z := by
  rcases hr with he | he
  · simpa [he] using h.with_loss
  have hm : b*(k*c-z)/c ≤ a := by
    rw [div_le_iff₀ h.hc]
    exact (mul_le_mul_of_nonneg_left he h.hb.le).trans (mul_le_mul_of_nonneg_right h.hab h.hc.le)
  simpa [proposed,min_eq_right hm] using h.fixed

theorem second (he : 0 < lower a b u v) :
    (k-1 : ℝ)*c-z < (c+b)*v := by
  have hm := h.positive_lower he
  unfold total at hm
  have hp : 0 ≤ c+a := by linarith [h.hc,h.hb,h.hab]
  linarith [mul_le_mul_of_nonneg_left h.hu' hp]

/-- The local p₂ charge, with dimensions made explicit. Dividing
through by c+b gives the normalized multiplier b/c on v. -/
theorem charged :
    proposed c b z k - total 1 c a b u v z < (b/c)*((c+b)*v) := by
  have hp := h.hc
  rcases (lower_nonneg (rho1 := a) (rho2 := b) (p1 := u) (p2 := v)).eq_or_lt with he | he
  · have hr := h.restricted (.inl he.symm)
    have hn := mul_nonneg (div_nonneg h.hb.le hp.le) (mul_nonneg (add_nonneg hp.le h.hb.le) h.hv)
    linarith
  have h1 := mul_lt_mul_of_pos_left (h.second he) h.hb
  have h2 := mul_lt_mul_of_pos_left (h.positive_lower he) hp
  have h3 := mul_le_mul_of_nonneg_right h.hab hp.le
  unfold proposed
  field_simp
  linarith only [h1,h2,h3]

theorem two_deficit (hk : k = 2) (he : 0 < lower a b u v) :
    proposed c b z k - total 1 c a b u v z < 2*b-a := by
  have hm := h.positive_lower he
  have hp := h.hc
  have hn := mul_nonneg h.hb.le h.hz
  subst k
  unfold proposed
  norm_num at hm ⊢
  field_simp
  linarith only [mul_lt_mul_of_pos_left hm hp,hn]

end Input

/-- The provisional deficit cap in the same paragraph of Core §12
does not extend to target three. -/
theorem three_deficit :
    Input 1 (2/5) (2/5) 1 1 (2/3) 3 ∧
    0 < lower (2/5) (2/5) 1 1 ∧
    proposed 1 (2/5) (2/3) 3 - total 1 1 (2/5) (2/5) 1 1 (2/3) = 7/15 ∧
    ¬ (proposed 1 (2/5) (2/3) 3 - total 1 1 (2/5) (2/5) 1 1 (2/3) ≤ 2*(2/5)-2/5) := by
  constructor
  · constructor <;> norm_num [lowerCount,rounded,lower]
  norm_num [lower,total,proposed]

end Arc

end
end Msverify.K3.Q1.Earlier
