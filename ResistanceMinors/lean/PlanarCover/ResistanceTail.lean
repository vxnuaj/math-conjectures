module
public import PlanarCover.ResistanceHitting

/-! A target-specific tail bound from the original problem and the
general finite cover bound used for the bundled trees. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {v : V} {h η : ℝ}

omit [Fintype V] in
lemma hit_cost (G : V → Finset V) (v : V) (t : ℕ) (x : V) :
    hit G v t x = cost G t {v} x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases e : x = v
    · simp [hit,cost,e]
    simp [hit,cost,e,funext ih]

lemma first_away (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {x : V} (i : x ≠ v) : 1 ≤ H G v x := by
  have a := off sc i
  have e : 0 ≤ ∑ y ∈ G x, H G v y := sum_nonneg (by intros; exact H_nn sc _ _)
  unfold lap at a
  apply le_of_mul_le_mul_left _ (degree_pos sc n x)
  linarith only [e,a]

lemma hit_bound_one (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (a : ∀ u, H G v u ≤ h) : 1 ≤ h := by
  obtain ⟨u,t⟩ := neighbors sc n v
  exact (first_away sc n (show u ≠ v by rintro rfl; exact sc.1 _ t)).trans (a _)

theorem target_tail (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (a : ∀ u, H G v u ≤ h) (p : 0 < η) (u : η < 1) (x : V) (t : ℕ) :
    (survival G {v} x t:ℝ) ≤ η⁻¹ * exp (-(1-η)*t/h) := by
  let m (x : V) := η*h + (1-η)*H G v x
  let q := 1 - (1-η)/h
  have one := hit_bound_one sc n a
  have hp : 0 < h := by linarith
  have pos : 0 < 1-η := by linarith
  have mlo (x) : η*h ≤ m x := le_add_of_nonneg_right (mul_nonneg pos.le (H_nn sc _ _))
  have mup (x) : m x ≤ h := by
    unfold m; linarith only [mul_le_mul_of_nonneg_left (a x) pos.le]
  have mpos (x) : 0 < m x := (mul_pos p hp).trans_le (mlo x)
  have qp : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have decay (t : ℕ) (x) : η*h*(late G t {v} x:ℝ) ≤ q^t*m x := by
    induction t generalizing x with
    | zero =>
      by_cases i : x = v
      · simp only [i,late,erase_singleton,Finset.not_nonempty_empty,if_false,Rat.cast_zero,
          pow_zero,one_mul,mul_zero]
        exact (mpos v).le
      have ne : x ∉ ({v} : Finset V) := by simpa
      simpa [late,erase_eq_of_notMem ne] using mlo x
    | succ t ih =>
      by_cases i : x = v
      · rw [i,late,erase_singleton]
        simp only [avg,empty_late,sum_const_zero,zero_div,Rat.cast_zero,mul_zero]
        exact mul_nonneg (pow_nonneg qp _) (mpos v).le
      have ne : x ∉ ({v} : Finset V) := by simpa
      rw [late,erase_eq_of_notMem ne,avg]
      push_cast
      have s : (∑ y ∈ G x, m y) = (G x).card * (m x - (1-η)) := by
        have e := off sc i
        unfold lap at e
        simp only [m,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
        rw [show (∑ y ∈ G x, H G v y) = (G x).card*H G v x - (G x).card by linarith]
        ring
      have d : m x - (1-η) ≤ q*m x := by
        unfold q
        rw [sub_mul,one_mul,sub_le_sub_iff_left,div_mul_eq_mul_div,div_le_iff₀ hp]
        exact mul_le_mul_of_nonneg_left (mup x) pos.le
      rw [← mul_div_assoc,div_le_iff₀ (degree_pos sc n x),mul_sum]
      refine (sum_le_sum (fun y _ => ih y)).trans ?_
      rw [← mul_sum,s,pow_succ]
      have e := mul_le_mul_of_nonneg_left d (mul_nonneg (pow_nonneg qp t) (degree_pos sc n x).le)
      linarith only [e]
  have ql : q ≤ exp (-(1-η)/h) := by
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-((1-η)/h))]
  rw [survival_eq]
  apply le_of_mul_le_mul_left _ (mul_pos p hp)
  refine (decay t x).trans ((mul_le_mul (pow_le_pow_left₀ qp ql t)
    (mup x) (mpos x).le (by positivity)).trans ?_)
  rw [← exp_nat_mul,show (t:ℝ)*(-(1-η)/h) = -(1-η)*t/h by ring]
  apply le_of_eq; field_simp

theorem mean_cover_bound (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {m p : ℕ} (hm : 0 < m) (a : ∀ v u, H G v u ≤ m) (size : Fintype.card V ≤ 2^p) (x : V) :
    Summable (tailProb G x) ∧ expected G x ≤ 2 * (m:ℝ) * (p+1) := by
  apply expectation
  intro t
  have h (v : V) (s : ℕ) (u : V) : hit G v s u ≤ m := by
    have z := cost_le sc n {v} u s
    rw [sum_singleton] at z
    rw [hit_cost]
    exact_mod_cast z.trans (a v u)
  exact_mod_cast Cover.cover G (neighbors sc n) m p hm h size t x

end Cover.Law
end
