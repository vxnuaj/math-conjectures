import SmallCaps.Reduction
import SmallCaps.Derivative

noncomputable section
namespace SmallCaps
open Real Finset
variable {m : ℕ}

private def step (p : ℝ) := (if 0 < p then 2 else -2) - 1/p

private theorem step_gap {p : ℝ} (hp : p ≤ -3 ∨ p = -1 ∨ 1 ≤ p) :
    1 ≤ 2 * (step (p+2) - step p) * p^2 := by
  unfold step
  rcases hp with h|rfl|h
  · rw [if_neg (by linarith), if_neg (by linarith)]
    have h0 : p ≠ 0 := by linarith
    have h2 : p+2 < 0 := by linarith
    have he : 2 * ((-2 - 1/(p+2)) - (-2 - 1/p)) * p^2 = 4*p/(p+2) := by
      field_simp [h2.ne]
      ring
    rw [he, le_div_iff_of_neg h2]
    linarith
  · norm_num
  · rw [if_pos (by linarith), if_pos (by linarith)]
    have h0 : 0 < p := by linarith
    field_simp
    nlinarith

/-- The density estimate is uniform from slope four onwards. -/
def large : ℝ := 4

theorem large_pos : 0 < large := by unfold large; positivity

theorem exp_linear_eight {x : ℝ} (hx : 8 ≤ x) : 64*x ≤ exp x := by
  have h7 : (256:ℝ) ≤ exp 7 := by
    have h := Real.add_one_le_exp (1/2)
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2 + 1) h 14
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact le_trans (by norm_num) hp
  have h := mul_le_mul h7 (Real.add_one_le_exp (x-7)) (by linarith) (exp_pos _).le
  rw [← Real.exp_add,show (7:ℝ)+(x-7)=x by ring] at h
  linarith only [h,hx]

private theorem density_step {z p : ℝ} (hz : large ≤ z)
    (hp : p ≤ -3 ∨ p = -1 ∨ 1 ≤ p) :
    512*z*φ (z*p) ≤ 4 * (step (p+2) - step p) := by
  have hz' := large_pos.trans_le hz
  have hs : 0 < √(2 * π) := by positivity
  have hb : 4 ≤ z := hz
  have hs' : 2 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  have hp' : p ≠ 0 := by rcases hp with h|h|h <;> linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hp')
  apply le_trans _ (show (2:ℝ) ≤ 4 * (step (p+2) - step p) * p^2 by linarith [step_gap hp])
  unfold φ
  rw [neg_div, Real.exp_neg, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hs,
    mul_right_comm (512*z), inv_eq_one_div, ← mul_div_assoc, mul_one,
    div_le_iff₀ (exp_pos _)]
  have hp2 : 1 ≤ p^2 := by rcases hp with h|h|h <;> nlinarith
  have h8 : 8 ≤ (z*p)^2/2 := by
    rw [mul_pow]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hp2 (sq_nonneg z)]
  have ha := exp_linear_eight h8
  have hd := mul_le_mul_of_nonneg_right hb (show 0 ≤ z*p^2 by positivity)
  linarith only [hd,ha,mul_le_mul_of_nonneg_right hs' (exp_pos ((z*p)^2/2)).le]

theorem walk_law (m : ℕ) (F : ℝ → ℝ) :
    E (fun x : Cube m => F (walk x)) = bin m F / 2^m := by
  simpa only [← walk_eq, card_univ, Fintype.card_fin] using
    block_law (univ : Finset (Fin m)) (fun _ => 1) F

private theorem choose_bound (l j : ℕ) :
    ((2*l+1).choose j : ℝ) ≤ 2 * ((2*l).choose l : ℝ) := by
  have hm : ∀ i, (2*l).choose i ≤ (2*l).choose l := by
    intro i
    simpa using Nat.choose_le_middle i (2*l)
  have ha : (2*l+1).choose j ≤ 2 * (2*l).choose l := by
    cases j with
    | zero => simpa using (show (2*l+1).choose 0 ≤ 2 * (2*l).choose l by
        rw [Nat.choose_zero_right]; have := Nat.choose_pos (show l ≤ 2*l by omega); omega)
    | succ j => rw [Nat.choose_succ_succ]; have := hm j; have := hm j.succ; omega
  exact_mod_cast ha

theorem walk_telescope (ho : Odd m) (F : ℝ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (G : ℝ → ℝ) {A : ℝ} (hG : ∀ p q, p < 0 → 1 < q → G q - G p ≤ A)
    (hg : ∀ p, p ≤ -3 ∨ p = -1 ∨ 1 ≤ p → F p ≤ G (p+2)-G p) :
    E (fun x : Cube m => F (walk x)) ≤ A*u m := by
  obtain ⟨l,rfl⟩ := ho
  let p := fun j : ℕ => 2*(j:ℝ)-((2*l+1:ℕ):ℝ)
  let C := ((2*l).choose l : ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  have he : bin (2*l+1) F ≤ 2*C*A := by
    unfold bin
    calc
      _ ≤ ∑ j ∈ range (2*l+1+1), 2*C * (G (p (j+1)) - G (p j)) := by
        apply sum_le_sum
        intro j _
        have hj : p j ≤ -3 ∨ p j = -1 ∨ 1 ≤ p j := by
          unfold p
          push_cast
          rcases lt_trichotomy j l with h|h|h
          · have h' : (j:ℝ)+1 ≤ l := by exact_mod_cast h
            left; linarith
          · subst j; right; left; ring
          · have h' : (l:ℝ)+1 ≤ j := by exact_mod_cast h
            right; right; linarith
        rw [show p (j+1) = p j + 2 by unfold p; push_cast; ring]
        change _ * F (p j) ≤ _
        have h1 := mul_le_mul_of_nonneg_right (choose_bound l j) (hF (p j))
        change _ ≤ 2*C * _ at h1
        linarith only [h1, mul_le_mul_of_nonneg_left (hg _ hj) hc]
      _ ≤ _ := by
        rw [← mul_sum, sum_range_sub (fun i => G (p i))]
        have h0 : p 0 < 0 := by unfold p; push_cast; linarith
        have h1 : 1 < p (2*l+1+1) := by unfold p; push_cast; linarith
        have h2 := hG _ _ h0 h1
        linarith only [mul_le_mul_of_nonneg_left h2 hc]
  rw [walk_law, u, show (2*l+1)/2=l by omega,show 2*l+1-1=2*l by omega,pow_succ]
  unfold C at he
  field_simp
  linarith only [he]

private theorem walk_test (ho : Odd m) (F : ℝ → ℝ) (hF : ∀ p, 0 ≤ F p)
    (hg : ∀ p, p ≤ -3 ∨ p = -1 ∨ 1 ≤ p → F p ≤ 4*(step (p+2)-step p)) :
    E (fun x : Cube m => F (walk x)) ≤ 16*u m := by
  apply walk_telescope ho F hF (fun y => 4*step y)
  · intro p q hp hq
    unfold step
    rw [if_pos (by linarith),if_neg hp.not_gt]
    linarith only [one_div_neg.mpr hp,one_div_pos.mpr (show 0 < q by linarith only [hq])]
  exact fun p hp => by linarith only [hg p hp]

def inverse_step (y : ℝ) :=
  if y=0 then 0 else if 0 < y then 17/16 - 1/(4*y^2) else -(17/16 - 1/(4*y^2))

theorem inverse_step_neg (y : ℝ) : inverse_step (-y) = -inverse_step y := by
  rcases lt_trichotomy y 0 with h|h|h
  · simp [inverse_step,h.ne,h.not_gt,neg_pos.mpr h]
  · simp [inverse_step,h]
  simp [inverse_step,h.ne',h,not_lt.mpr (neg_nonpos.mpr h.le)]

theorem inverse_step_bound {p : ℝ} (hp : 1 ≤ p) :
    1 / |p|^3 ≤ inverse_step (p+1)-inverse_step (p-1) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    norm_num [inverse_step]
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < p+1 := by positivity
  have h₂ : 0 < p-1 := by linarith
  rw [abs_of_pos h₀]
  unfold inverse_step
  rw [if_neg h₁.ne',if_pos h₁,if_neg h₂.ne',if_pos h₂]
  field_simp
  linarith only [show 1 ≤ p^2 by nlinarith only [hp]]

theorem walk_inverse (ho : Odd m) :
    E (fun x : Cube m => 1 / |walk x|^3) ≤ 17/8*u m := by
  apply walk_telescope ho (fun p => 1/|p|^3) (fun _ => by positivity)
    (fun p => inverse_step (p-1))
  · intro p q hp hq
    have h₁ : 0 < q-1 := by linarith
    have h₂ : p-1 < 0 := by linarith
    unfold inverse_step
    rw [if_neg h₁.ne',if_pos h₁,if_neg h₂.ne,if_neg h₂.not_gt]
    linarith only [show 0 ≤ 1/(4*(q-1)^2) by positivity,show 0 ≤ 1/(4*(p-1)^2) by positivity]
  intro p hp
  rw [show p+2-1 = p+1 by ring]
  rcases hp with h|h|h
  · have he := inverse_step_bound (p := -p) (by linarith)
    rw [abs_neg,show -p+1 = -(p-1) by ring,show -p-1 = -(p+1) by ring,
      inverse_step_neg,inverse_step_neg] at he
    linarith only [he]
  · rw [h]
    norm_num [inverse_step]
  exact inverse_step_bound h

theorem R_small {z : ℝ} (ho : Odd m) (hz : large ≤ z) :
    2*z*R m z ≤ u m / 8 := by
  have hz' := large_pos.trans_le hz
  have h := walk_test ho (fun w => 512*z*φ (z*w))
    (fun w => mul_nonneg (by positivity) (φ_pos _).le) (fun _ => density_step hz)
  rw [E_mul] at h
  unfold R
  linarith only [h]

theorem response_lt (z : ℝ) : response z < 1 :=
  (response_increasing (lt_add_one z)).trans_le
    (response_increasing.monotone.ge_of_tendsto response_limit _)

theorem corr_shortfall (ho : Odd m) (z : ℝ) :
    u m * (1 - response z) / 2 ≤ m * u m - corr m z := by
  let F := fun y : ℝ => |y| - |y| * response (z*|y|)
  have e : (m:ℝ)*u m - corr m z = bin m F / 2^m := by
    rw [← walk_law, ← walk_mean ho]
    simp only [corr, E, F, sum_sub_distrib, sub_div]
  rw [e]
  obtain ⟨l,rfl⟩ := ho
  have hf : ∀ j : ℕ, 0 ≤ F (2*j-((2*l+1:ℕ):ℝ)) := by
    intro j
    exact sub_nonneg.mpr (mul_le_of_le_one_right (abs_nonneg _) (response_lt _).le)
  have hl : l ∈ range (2*l+1+1) := mem_range.mpr (by omega)
  have h := single_le_sum (f := fun j => ((2*l+1).choose j:ℝ) * F (2*j-((2*l+1:ℕ):ℝ)))
    (fun j _ => mul_nonneg (by positivity) (hf j)) hl
  have he : F (2*l-((2*l+1:ℕ):ℝ)) = 1-response z := by
    unfold F
    push_cast
    rw [show 2*(l:ℝ)-(2*l+1) = -1 by ring]
    simp
  rw [he] at h
  rw [u, show (2*l+1)/2=l by omega, show 2*l+1-1=2*l by omega]
  have hh : ((2*l).choose l:ℝ) ≤ ((2*l+1).choose l:ℝ) := by exact_mod_cast Nat.choose_le_succ (2*l) l
  have hx := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (response_lt z).le)
  have hu := hx.trans h
  change _ ≤ bin (2*l+1) F at hu
  rw [pow_succ, div_mul_eq_mul_div]
  field_simp
  linarith only [hu]

theorem window_near (ho : Odd m) (z : ℝ)
    (hc : cutoff m * M (m+2) ≤ corr m z) :
    (m:ℝ) * (1 - response z) ≤ 4 := by
  have hu := u_pos ho.pos
  have hmp := M_pos ho.pos
  have h1 := mul_le_mul_of_nonneg_right (corr_shortfall ho z) hu.le
  have h2 := mul_le_mul_of_nonneg_right hc hu.le
  unfold cutoff at h2
  rw [mul_right_comm, div_mul_cancel₀ _ hu.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right (M_step ho).le hmp.le
  have hd : u m ^ 2 * (1 - response z) ≤ 4 * (V m - V (m+2)) := by
    have hv : (m:ℝ)*u m^2 = M m^2 := (V_formula m).symm
    unfold V
    linarith only [h1,h2,h3,hv]
  have hp : 0 < ((m:ℝ)+1)^2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right hd hp.le
  have hs : (m:ℝ)^2 ≤ ((m:ℝ)+1)^2 := by gcongr; linarith
  have h5 := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (sq_nonneg (u m)) (sub_nonneg.mpr (response_lt z).le))
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hpos : 0 < (m:ℝ)*u m^2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h4,h5,V_step ho,V_formula m,hpos]

theorem eventual_small : ∃ m₁ : ℕ, ∀ m ≥ m₁, Odd m → ∀ z : ℝ,
    cutoff m * M (m+2) ≤ corr m z → 2*z*R m z ≤ u (m+2) := by
  have hg := sub_pos.mpr (response_lt large)
  obtain ⟨m₁,hm₁⟩ := exists_nat_gt (4 / (1-response large))
  refine ⟨m₁,fun m hm ho z hz => ?_⟩
  have hm' : (m₁:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast ho.pos
  have hm2 := (div_lt_iff₀ hg).mp (hm₁.trans_le hm')
  have hlarge : large ≤ z := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left (response_increasing h).le (by positivity : (0:ℝ) ≤ m)
    linarith only [window_near ho z hz,hm2,h']
  apply le_trans ((R_small ho hlarge).trans (show u m / 8 ≤ u m / 2 by linarith [u_pos ho.pos]))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
  rw [u_step ho]
  linarith only [mul_le_mul_of_nonneg_left hm1 (u_pos ho.pos).le]

end SmallCaps
