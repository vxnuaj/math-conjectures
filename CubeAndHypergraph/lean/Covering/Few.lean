import Covering.Repair

/-! One and two hits, and an additive estimate for all demands
up to half the number of star sets. -/
open Real
noncomputable section
namespace Cube

def digits (q : ℕ) := Nat.log 2 q + 1
def reserve (q d : ℕ) := d * (digits q+1)
def budget (q d : ℕ) := d^2 * digits q

variable {q n d l t : ℕ}

lemma digits_ge (hq : 2 ≤ q) : 2 ≤ digits q := by
  have he : Nat.log 2 2 ≤ Nat.log 2 q := Nat.log_mono_right hq
  rw [show Nat.log 2 2 = 1 by decide] at he
  exact Nat.succ_le_succ he

lemma budget_ge (hq : 2 ≤ q) (hd : 0 < d) : 2 ≤ budget q d :=
  (digits_ge hq).trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma number_le (q d l : ℕ) : number q d l ≤ 2^reserve q d := by
  have he : q ≤ 2^digits q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  rw [reserve,mul_add,mul_one,add_comm,pow_add,mul_comm d,pow_mul,number]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow ..) ((Nat.pow_le_pow_left he _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.sub_le ..)))

lemma test_budget (hq : 2 ≤ q) (hd : 0 < d) :
    tests q d 0 d (reserve q d) + reserve q d ≤ 5 * budget q d := by
  unfold tests reserve budget
  rw [Nat.sub_zero]
  change (d+d+d*(digits q+1)+digits q)*d + d*(digits q+1) ≤ _
  have h : d ≤ d^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right (2*digits q+1) h,
    Nat.mul_le_mul_left (d^2) (digits_ge hq)]

lemma size_zero (q d l : ℕ) : size q d l 0 = d.choose l := by simp [size]

variable [NeZero q]

theorem few (I : Type) [Fintype I] [DecidableEq I] (hq : 2 ≤ q) (hd : 0 < d)
    (hl : l ≤ d) (ht : t ≤ d.choose l) (ht' : 2*t ≤ d.choose l+2) :
    affordable I q d l t ((40*(budget q d:ℝ) + 8*t + 4) / number q d l) := by
  let N := (number q d l : ℝ)
  let D := (budget q d : ℝ)
  let P := (20*D + 4*t)/N
  have hN : 0 < N := Nat.cast_pos.mpr (number_pos hl)
  have hD : 2 ≤ D := by unfold D; exact_mod_cast budget_ge hq hd
  have ht'': t ≤ number q d l := ht.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _)))
  by_cases hp : P ≤ 1
  · have hn : 0 ≤ P := by
      unfold P
      have : 0 < D := by linarith
      positivity
    have he : Enough q d l t 0 0 P (2*t) := by
      rw [Enough,size_zero]
      refine ⟨hq,hl,le_rfl,Nat.choose_pos hl,hn,by positivity,0,le_rfl,Or.inl ht,?_⟩
      have hh : 2*(t:ℝ) ≤ (d.choose l:ℝ)+2 := by exact_mod_cast ht'
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    have hf : 2^tests q d 0 d (reserve q d) *
        failBound (1/2) (2*t) P 1 (tail q d l 0) ≤ 1/2^reserve q d := by
      apply fail_le _ (by norm_num)
      have hc : ((tests q d 0 d (reserve q d)+reserve q d:ℕ):ℝ) ≤ 5*D :=
        by unfold D; exact_mod_cast test_budget hq hd
      have hg := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
        (Nat.cast_nonneg (tests q d 0 d (reserve q d)+reserve q d) : (0:ℝ) ≤ _)
      have hm : P * (tail q d l 0:ℝ) = 20*D+4*t := by
        rw [tail_zero]; exact div_mul_cancel₀ _ hN.ne'
      linarith
    have hu : (1:ℝ)/2^reserve q d ≤ 1/N :=
      one_div_le_one_div_of_le hN (by unfold N; exact_mod_cast number_le q d l)
    apply (repair I he hp (by norm_num : (0:ℝ) < 1) (fun _ => (weight_one ..).le)
      (by norm_num : (0:ℝ) ≤ 1/2) hd hf).mono le_rfl
    change _ ≤ (40*D+8*t+4)/N
    rw [div_self (Nat.cast_ne_zero.mpr hd.ne')]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hu) hu)
      (by norm_num : (0:ℝ) ≤ 1+1))
    unfold P
    field_simp; linarith
  apply (full I ht'').mono le_rfl
  change 1 ≤ (40*D+8*t+4)/N
  rw [le_div_iff₀ hN]
  have he := (lt_div_iff₀ hN).mp (lt_of_not_ge hp)
  linarith

lemma budget_log (q d : ℕ) [NeZero q] :
    (budget q d:ℝ) ≤ (d:ℝ)^2 * (1 + log q/log 2) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  rw [budget,Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [digits,Nat.cast_add,Nat.cast_one,add_comm]
  apply add_le_add_right
  rw [le_div_iff₀ h,← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne q))

theorem small (hq : 2 ≤ q) (hn : d ≤ n) (hl : l < d)
    (ht : 1 ≤ t) (ht' : t ≤ 2) (hk : t ≤ d.choose l) :
    density q n d l t ≤ 52*(d:ℝ)^2 * (1 + log q / log 2) / number q d l := by
  have htn : t ≤ number q d l := hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _)))
  apply (density_bound hn hl.le htn).mpr
  apply (few _ hq (by omega) hl.le hk (by omega)).mono le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : (t:ℝ) ≤ 2 := by exact_mod_cast ht'
  have hc : (2:ℝ) ≤ budget q d := by exact_mod_cast budget_ge hq (show 0 < d by omega)
  linarith [budget_log q d]

end Cube
