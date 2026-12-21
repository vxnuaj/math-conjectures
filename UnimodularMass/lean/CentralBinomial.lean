import BinomialMinimum
noncomputable section
open Real
namespace Mass.Bits

def center (l : ℕ) : ℝ := l.centralBinom / (4:ℝ)^l

theorem next (l : ℕ) :
    center (l+1) * (2*l+2) = center l * (2*l+1) := by
  have e : ((l:ℝ)+1) * (l+1).centralBinom = 2 * (2*l+1) * (l.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ l
  unfold center
  rw [pow_succ]
  field_simp
  linarith

theorem propagate {c : ℝ} (hc : 0 ≤ c) {l : ℕ} (h : 1 ≤ (4*l-c)*(center l)^2) :
    1 ≤ (4*((l+1:ℕ):ℝ)-c)*(center (l+1))^2 := by
  push_cast
  have p : 0 < (2*(l:ℝ)+2)^2 := by positivity
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc _ (_^2),← mul_pow,next,mul_pow]
  refine (mul_le_mul_of_nonneg_right h p.le).trans ?_
  rw [mul_right_comm (4*(l:ℝ)-c),← mul_assoc,mul_right_comm (4*((l:ℝ)+1)-c)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) l)]

theorem evenCenter (l : ℕ) (h : 1 ≤ l) :
    1 ≤ (4*(l:ℝ))*(center l)^2 := by
  induction l,h using Nat.le_induction with
  | base => norm_num [center,Nat.centralBinom,Nat.choose]
  | succ l _ ih =>
    simpa using propagate (c := 0) le_rfl (l := l) (by simpa using ih)

theorem oddCenter (l : ℕ) (h : 4 ≤ l) :
    1 ≤ (4*(l:ℝ)-2)*(center l)^2 := by
  induction l,h using Nat.le_induction with
  | base => norm_num [center,show Nat.centralBinom 4 = 70 by decide]
  | succ l _ ih => exact propagate (by norm_num) ih

theorem evenMass (l : ℕ) : mass l l = center l := by
  rw [mass,center,Nat.centralBinom,← two_mul l]
  rw [show (l:ℝ)+l = 2*l by ring,mul_pow,pow_mul,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num]
  have e := selfPowPos l
  rw [pow_right_comm (l:ℝ),sq]
  field_simp

theorem oddFactor (l : ℕ) :
    1 ≤ (((2:ℝ)*l)/(2*l+1))^l * ((2*(l+1:ℝ))/(2*l+1))^(l+1) := by
  let a := 2*(l:ℝ)+1
  have ap : 0 < a := by unfold a; positivity
  have d : -2 ≤ -(1/a^2) := by
    rw [le_neg,div_le_iff₀ (by positivity)]
    unfold a; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have h : 1 ≤ (1+(l:ℝ)*(-(1/a^2))) * ((a+1)/a) := by
    field_simp
    unfold a; nlinarith
  have e := h.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow d l)
    (by positivity : 0 ≤ (a+1)/a))
  rw [pow_succ,← mul_assoc,← mul_pow]
  rw [show 2*((l:ℝ)+1) = a+1 by unfold a; ring]
  rw [show 2*(l:ℝ)/(2*l+1) * ((a+1)/(2*l+1)) = 1 + -(1/a^2) by
    unfold a; field_simp; ring]
  exact e

theorem oddMass (l : ℕ) : center (l+1) ≤ mass l (l+1) := by
  have eq : (l+1).centralBinom = 2 * (l+(l+1)).choose l := by
    rw [Nat.centralBinom,show 2*(l+1) = (l+(l+1))+1 by omega,Nat.choose_succ_succ',
      Nat.choose_symm_of_eq_add (show l+(l+1) = l+(l+1) from rfl),two_mul]
  have e := le_mul_of_one_le_right (by unfold center; positivity : 0 ≤ center (l+1)) (oddFactor l)
  apply e.trans_eq
  rw [center,eq,mass,div_pow,div_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    show (l:ℝ)+(l+1) = 2*l+1 by ring,pow_add,mul_pow,mul_pow,pow_succ (4:ℝ),
    show (4:ℝ)^l = (2:ℝ)^l*2^l by rw [← mul_pow]; norm_num,pow_succ (2:ℝ)]
  field_simp
  ring

theorem oddBound (l : ℕ) : 1 ≤ 2*((l:ℝ)+(l+1))*(mass l (l+1))^2 := by
  by_cases small : l < 3
  · interval_cases l <;> norm_num [mass,Nat.choose]
  have c := oddCenter (l+1) (by omega)
  rw [show 4*((l+1:ℕ):ℝ)-2 = 2*((l:ℝ)+(l+1)) by push_cast; ring] at c
  exact c.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold center; positivity) (oddMass l) 2) (by positivity))

theorem meanBound (a b : ℕ) (ne : 0 < a+b) : 1 ≤ 2*((a:ℝ)+b)*(mass a b)^2 := by
  obtain ⟨i,j,e,u,h⟩ := near a b
  have eq : (i:ℝ)+j = (a:ℝ)+b := by exact_mod_cast e
  rw [← eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (massNN i j) h 2) (by positivity))
  rcases u with e'|e' <;> subst j
  · rw [evenMass,show 2*((i:ℝ)+i) = 4*i by ring]
    exact evenCenter i (by omega)
  push_cast
  exact oddBound i
end Mass.Bits
