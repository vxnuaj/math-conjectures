import Mathlib.Analysis.Complex.ExponentialBounds
import Covering.BasicPrice

/-! Rounding powers and interpolation of an integer demand. -/
noncomputable section
open Real
namespace Cube.Alphabet
variable {a r k u q K t m : ℕ}

lemma next_power (ha : 0 < a) (har : a ≤ r) : (r+1)^a ≤ 3*r^a := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (ha.trans_le har)
  have e : (1/(r:ℝ)+1)^a ≤ 3 := by
    apply (pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(r:ℝ))) a).trans
    rw [← exp_nat_mul,mul_one_div]
    exact (exp_le_exp.mpr ((div_le_one rp).mpr (by exact_mod_cast har))).trans
      (by linarith [exp_one_lt_d9])
  have h := mul_le_mul_of_nonneg_right e (pow_nonneg rp.le a)
  rw [← mul_pow,add_mul,div_mul_cancel₀ _ rp.ne',one_mul,add_comm (1:ℝ)] at h
  exact_mod_cast h

lemma root_choice (ha : 0 < a) (hu : 0 < u) (hq : u ≤ q) :
    ∃ r, 0 < r ∧ r ≤ q ∧ u ≤ r^a ∧ (r-1)^a < u := by
  have h : ∃ r, u ≤ r^a := ⟨q,hq.trans (Nat.le_self_pow ha.ne' q)⟩
  let r := Nat.find h
  have hr : u ≤ r^a := Nat.find_spec h
  have hp : 0 < r := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_pow ha.ne'] at hr
    omega
  exact ⟨r,hp,Nat.find_min' h (hq.trans (Nat.le_self_pow ha.ne' q)),hr,
    lt_of_not_ge (Nat.find_min h (show r-1 < r by omega))⟩

lemma small_quotient (hr : 0 < r) (hrq : r ≤ q) (hp : (r-1)^a < u) (hu : u ≤ q)
    (hk : q/r < a) : q ≤ 2*a^2 := by
  have h1 : 1 ≤ q/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
  have ha : 2 ≤ a := by omega
  have e : q < r*a := (Nat.lt_mul_div_succ q hr).trans_le (Nat.mul_le_mul_left _ hk)
  by_cases hz : r = 1
  · rw [hz,one_mul] at e
    nlinarith
  have hl : (r-1)^2 < r*a :=
    (Nat.pow_le_pow_right (show 0 < r-1 by omega) ha).trans_lt ((hp.trans_le hu).trans e)
  have h : r ≤ 2*a := by nlinarith [show r-1+1=r by omega]
  exact e.le.trans ((Nat.mul_le_mul_right a h).trans_eq (by ring))

lemma quotient_cost (hr : 0 < r) (ha : 0 < a) (hk : a ≤ q/r) :
    q^a ≤ 3*(r*(q/r))^a := by
  apply (Nat.pow_le_pow_left (Nat.lt_mul_div_succ q hr).le a).trans
  simp only [mul_pow]
  rw [mul_left_comm 3]
  exact Nat.mul_le_mul_left _ (next_power ha hk)

lemma crossing (hm : 0 < m) (ht : 0 < t) (hk : K ≤ 2*t)
    (hu : t ≤ K*q^m) :
    ∃ j < m, ∃ u, 0 < u ∧ u ≤ q ∧ t ≤ K*q^j*u ∧ K*q^j*u ≤ 3*t := by
  have e : ∃ j, t ≤ K*q^j*q := ⟨m-1,by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm]; exact hu⟩
  let j := Nat.find e
  have hj : j < m := by
    have hi : j ≤ m-1 := Nat.find_min' e (by
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm]; exact hu)
    omega
  have hj' : K*q^j ≤ 2*t := by
    by_cases hz : j = 0
    · simpa [hz] using hk
    have h : K*q^(j-1)*q < t := lt_of_not_ge (Nat.find_min e (show j-1 < j by omega))
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
    omega
  have f : ∃ u, t ≤ K*q^j*u := ⟨q,Nat.find_spec e⟩
  let u := Nat.find f
  have hh : t ≤ K*q^j*u := Nat.find_spec f
  have hp : 0 < u := by
    by_contra! he
    rw [show u=0 by omega,mul_zero] at hh
    omega
  refine ⟨j,hj,u,hp,Nat.find_min' f (Nat.find_spec e),hh,?_⟩
  have s : K*q^j*(u-1) < t := lt_of_not_ge (Nat.find_min f (show u-1 < u by omega))
  rw [Nat.mul_sub,mul_one] at s
  omega

end Cube.Alphabet
