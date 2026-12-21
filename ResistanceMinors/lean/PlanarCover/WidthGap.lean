module
public import PlanarCover.OrderCost
/-! Exact remainder in the optimization at fixed graph order. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {a b : V}

def widthGap (x y s R : ℝ) :=
  (x-y)^2*((x+y)^2+4*x*y)*R^3 +
  16*x^2*y^2*(2/x-s^3/y^2)^2*(16/x+s^3/y^2)

lemma widthGap_nn {x y s R : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) (hr : 0 ≤ R) :
    0 ≤ widthGap x y s R := by
  unfold widthGap
  positivity

lemma gap_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s R : ℝ) :
    (x+y)^4*R^3 - (12*s)^3 =
    widthGap x y s R + 16*x^2*y^2*(R^3 - (4/x+s^3/y^2)^3) := by
  unfold widthGap
  field_simp
  ring

theorem order_gap (sc : SimpleConnected G) (ne : a ≠ b)
    {s : ℕ} (e : distance G a b = s+4) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y+2 = Fintype.card V ∧
      4/x + (s:ℝ)^3/y^2 ≤ resistance G a b ∧
      widthGap x y s (resistance G a b) ≤
        (Fintype.card V - (2:ℝ))^4*(resistance G a b)^3 - (12*(s:ℝ))^3 := by
  obtain ⟨x,y,hx,hy,n,p⟩ := cost_decomposition sc ne e
  refine ⟨x,y,hx,hy,n,p,?_⟩
  rw [← n,add_sub_cancel_right,gap_identity hx hy]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) p 3))

omit [DecidableEq V] in
lemma complete_bound (ne : a ≠ b) :
    2*capacity G a b ≤ Fintype.card V := by
  classical
  let h := fun x : V => (if x = a then (1:ℚ) else 0) - (if x = b then (1:ℚ) else 0)
  let f := fun x : V => (1+h x)/2
  have ha : f a = 1 := by norm_num [f,h,ne]
  have hb : f b = 0 := by norm_num [f,h,Ne.symm ne]
  have c (x) : h x ^ 2 = (if x = a then (1:ℚ) else 0) + (if x = b then (1:ℚ) else 0) := by
    unfold h
    split_ifs <;> first | norm_num1; done | grind
  have s : (∑ x, h x) = 0 := by simp [h,sum_sub_distrib]
  have w : (∑ x, h x^2) = 2 := by simp [c,sum_add_distrib]; norm_num
  have e : E G f ≤ (Fintype.card V:ℚ) := by
    have g : E G f ≤ ∑ x : V, ∑ y : V, ((h x)^2+(h y)^2-2*h x*h y)/4 := by
      refine sum_le_sum fun x _ => ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (G x))
        (f := fun y => (f x-f y)^2) (fun _ _ _ => sq_nonneg _)) ?_
      exact sum_le_sum fun y _ => le_of_eq (by unfold f; ring)
    refine g.trans_eq ?_
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,s,w,sum_const,
      nsmul_eq_mul,card_univ,mul_zero,sub_zero]
    ring
  exact (cap_le ha hb).trans (by exact_mod_cast e)

end Cover.Voltage.Bands
end

