import SmallCaps.TailInverse

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

def mass (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^n
def level (n j : ℕ) : ℝ := 2*j - (n:ℝ)

theorem mass_nn (n j : ℕ) : 0 ≤ mass n j := by unfold mass; positivity

theorem mass_right (hj : j ≤ n) :
    mass n (j+1) * (j+1:ℝ) = mass n j * (n-(j:ℝ)) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add_one] at he
  rw [mass,mass,div_mul_eq_mul_div,div_mul_eq_mul_div,he]

theorem center_sq {i : ℕ} (hi : 3 ≤ i) :
    (3*((2*i+1:ℕ):ℝ)-1)*u (2*i+1)^2 ≤ 196/100 := by
  induction i,hi using Nat.le_induction with
  | base => norm_num [u,Nat.choose]
  | succ i _ ih =>
    let n := 2*i+1
    have ho : Odd n := ⟨i,rfl⟩
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast ho.pos
    have hs := u_step ho
    have he := congrArg (fun x : ℝ => x^2) hs
    rw [mul_pow,mul_pow] at he
    rw [show 2*(i+1)+1 = n+2 by unfold n; omega]
    change (3*(n:ℝ)-1)*u n^2 ≤ 196/100 at ih
    have hm : (3*((n:ℝ)+2)-1)*n^2 ≤ (3*n-1)*(n+1:ℝ)^2 := by
      linarith only [hn]
    push_cast
    apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    rw [mul_assoc,he]
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (u n)),
      mul_le_mul_of_nonneg_right ih (sq_nonneg ((n:ℝ)+1))]

theorem central_even (i : ℕ) : mass (2*i) i = u (2*i+1) := by
  simp only [mass,u,show 2*i+1-1=2*i by omega,show (2*i+1)/2=i by omega]

theorem central_odd (i : ℕ) : mass (2*i+1) (i+1) = u (2*(i+1)+1) := by
  rw [← central_even,show 2*(i+1)=2*i+1+1 by omega]
  have he : (2*i+1).choose i = (2*i+1).choose (i+1) := by
    rw [← Nat.choose_symm (show i ≤ 2*i+1 by omega),show 2*i+1-i=i+1 by omega]
  rw [mass,mass,Nat.choose_succ_succ' (2*i+1) i,he,pow_succ _ (2*i+1)]
  push_cast
  ring

theorem central_bound (hn : 6 ≤ n) :
    mass n ((n+1)/2) * √(n:ℝ) ≤ 81/100 := by
  have hm : 3*(n:ℝ)*mass n ((n+1)/2)^2 ≤ 196/100 := by
    rcases Nat.even_or_odd n with ⟨i,hi⟩|⟨i,hi⟩
    · rw [show n=2*i by omega,show (2*i+1)/2=i by omega,central_even]
      have h := center_sq (i := i) (by omega)
      push_cast at h ⊢
      linarith only [h,sq_nonneg (u (2*i+1))]
    rw [hi,show (2*i+1+1)/2=i+1 by omega,central_odd]
    have h := center_sq (i := i+1) (by omega)
    push_cast at h ⊢
    linarith only [h,sq_nonneg (u (2*(i+1)+1))]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [hm]

end SmallCaps.Binomial

