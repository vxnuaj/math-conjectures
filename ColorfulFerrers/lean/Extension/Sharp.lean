import Extension.Endpoint
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Layer
variable (m t : ℕ) [NeZero m] [NeZero t]

abbrev size (m t : ℕ) := 2*m*t
abbrev Index (m t : ℕ) := Fin m → Fin t

omit [NeZero t] in
theorem depth (x : Index m t) : ∑ j, (x j).val < m*t := by
  calc
    _ < ∑ _ : Fin m, t := sum_lt_sum_of_nonempty univ_nonempty fun j _ => (x j).isLt
    _ = _ := by simp

def stairs (x : Index m t) : Fin (m+1) → Fin (size m t) :=
  Fin.cons (α := fun _ => Fin (size m t))
    (⟨m*t - 1 - ∑ j, (x j).val, by
      have h := depth m t x
      unfold size;rw [mul_assoc];omega⟩)
    (fun i => ⟨(x i).val,by
      have le : t ≤ m*t := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
      have := (x i).isLt
      unfold size;rw [mul_assoc];omega⟩)

omit [NeZero t] in
theorem ascending : Anti (stairs m t) := by
  intro x y ne
  by_contra! he
  have le (j : Fin m) : (x j).val ≤ (y j).val := by
    simpa [stairs] using he j.succ
  have lt : ∑ j, (x j).val < ∑ j, (y j).val := by
    apply sum_lt_sum (fun j _ => le j)
    by_contra! bad
    exact ne (funext fun j => Fin.ext ((le j).antisymm (bad j (mem_univ j))))
  have zer : m*t-1-(∑ j, (x j).val) ≤ m*t-1-(∑ j, (y j).val) := by
    simpa [stairs] using he 0
  have := depth m t y
  omega

omit [NeZero t] in
theorem shallow : small (stairs m t) := by
  intro x i
  cases i using Fin.cases
  · have := depth m t x
    simp only [stairs,Fin.cons_zero,size,mul_assoc]
    omega
  rename_i j
  have le : t ≤ m*t := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have := (x j).isLt
  simp only [stairs,Fin.cons_succ,size,mul_assoc]
  omega

theorem unit_cost :
    target (stairs m t) = 1/((4*(m:ℝ))^(m+1)*t) := by
  have pm := Nat.pos_of_ne_zero (NeZero.ne m)
  have pt := Nat.pos_of_ne_zero (NeZero.ne t)
  simp only [target,size,Index,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat]
  rw [show (2:ℝ)*(2*m*t) = 4*m*t by ring,mul_pow _ (t:ℝ),pow_succ (t:ℝ)]
  field_simp

theorem cost_exp :
    2 * (Fintype.card (Index m t) : ℝ) / (((size m t : ℕ) : ℝ)^Fintype.card (Fin (m+1)))^2 =
      (2/((2*(m:ℝ))^(m+1))^2) / (t:ℝ)^(m+2) := by
  have pm := Nat.pos_of_ne_zero (NeZero.ne m)
  have pt := Nat.pos_of_ne_zero (NeZero.ne t)
  simp only [size,Index,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat]
  rw [mul_pow _ (t:ℝ),pow_succ (t:ℝ) m,pow_add (t:ℝ) m 2]
  field_simp

theorem decay (d : ℕ) (a c b u : ℝ) (ha : a < d) (hc : 0 < c) (hb : 0 < b) (hu : 0 < u) :
    ∃ t : ℕ, 0 < t ∧ b/(t:ℝ)^d < c*(1/(u*t))^a := by
  let B := b * u^a / c
  have hB : 0 < B := by unfold B; positivity
  have hd := sub_pos.mpr ha
  obtain ⟨t,h⟩ := exists_nat_gt (B ^ ((d:ℝ)-a)⁻¹)
  have ht := (Real.rpow_pos_of_pos hB _).trans h
  have e := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hB _).le h hd
  rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hd.ne', Real.rpow_one,
    Real.rpow_sub ht, Real.rpow_natCast] at e
  refine ⟨t,by exact_mod_cast ht,?_⟩
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,Real.mul_rpow hu.le ht.le]
  unfold B at e
  have h1 : 0 < u^a := by positivity
  have h2 : 0 < (t:ℝ)^a := by positivity
  field_simp at e ⊢
  linarith only [e]

theorem optimal_power (a c : ℝ) (ha : 0 < a) (ha' : a < (m:ℝ) + 2) (hc : 0 < c) :
    ∃ t : ℕ, ∃ _ht : NeZero t,
      let k := stairs m t
      let o : Point (V (Fin (m+1)) (size m t)) := fun _ => (0,0)
      0 < Hbox (law _ _) o univ (family k) ∧ 0 < quotient k o ∧ quotient k o < 1 ∧
      ∀ T, Ample univ T →
        Real.exp (-c * edits (law _ _) (family k) T ^ a) < quotient k o := by
  have pm := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨t,ht,h⟩ := decay (m+2) a c (2/((2*(m:ℝ))^(m+1))^2) ((4*(m:ℝ))^(m+1))
    (by simpa using ha') hc (by positivity) (by positivity)
  letI : NeZero t := ⟨ht.ne'⟩
  refine ⟨t, inferInstance,?_⟩
  intro k o
  have hn : 2 ≤ size m t := by
    unfold size
    exact (Nat.le_mul_of_pos_right 2 pm).trans (Nat.le_mul_of_pos_right _ ht)
  obtain ⟨hp,_,_,lo,r,l⟩ := endpoint k o (ascending m t) (shallow m t) hn
  have tk : 0 < target k := by unfold k;rw [unit_cost]; positivity
  refine ⟨hp,(Real.exp_pos _).trans_le r,l.trans_lt (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity))),fun T g => ?_⟩
  apply lt_of_lt_of_le _ r
  rw [Real.exp_lt_exp,neg_mul,neg_mul,neg_div,neg_lt_neg_iff,cost_exp]
  rw [← unit_cost m t] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow tk.le (lo T g) ha.le) hc.le)
end Layer
end Ferrers.Stab
