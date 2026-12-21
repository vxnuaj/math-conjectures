import Covering.FlatCount
import Covering.FiniteRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sample only at rank ceil(log₂ t), even when the ambient rank is
arbitrarily large. -/
noncomputable section
open Finset Real
namespace Polar

def slack (t : ℕ) : ℝ := 4*((Nat.clog 2 t:ℝ)+1)/√(t:ℝ)
def allowance (t : ℕ) := (1+4*slack t)*((t:ℝ)+1)

variable {d k t : ℕ}

lemma slack_nn (t) : 0 ≤ slack t := by unfold slack; positivity

lemma clog_range (ht : 0 < t) : t ≤ 2^Nat.clog 2 t ∧ 2^Nat.clog 2 t ≤ 2*t := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases hh : 1 < t
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hh
    have e : 2^(Nat.clog 2 t) = 2^(Nat.clog 2 t - 1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (Nat.clog_pos (by decide) hh)]
    rw [Nat.pred_eq_sub_one] at h; rw [e]; omega
  rw [Nat.clog_of_right_le_one (by omega : t ≤ 1),pow_zero]
  omega

lemma slack_square (ht : 0 < t) :
    slack t ^ 2 * t / 8 = 2*((Nat.clog 2 t:ℝ)+1)^2 := by
  have h : (0:ℝ) < t := Nat.cast_pos.mpr ht
  rw [slack,div_pow,sq_sqrt h.le]; field_simp; ring

lemma slack_small (ht : 0 < t) : 1 / 2^(Nat.clog 2 t) ≤ slack t := by
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hs : √(t:ℝ) ≤ t := by
    nlinarith [sq_sqrt hp.le]
  have hl : (t:ℝ) ≤ 2^(Nat.clog 2 t) := by exact_mod_cast (clog_range ht).1
  apply (one_div_le_one_div_of_le hp hl).trans
  unfold slack
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 t)) hp.le]

lemma flat_fail (ht : 0 < t) (k : ℕ) (hk : k = Nat.clog 2 t) :
    (flats k).card * exp (-(slack t^2*t/8)) ≤ slack t := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ((flats k).card:ℝ) ≤ 2^(2*k*(k+1)) by exact_mod_cast flat_count k) (exp_pos _).le)
  apply le_trans _ (slack_small ht)
  rw [← hk,le_div_iff₀ (by positivity),mul_right_comm,← pow_add,slack_square ht,← hk,
    ← exp_log (show 0 < (2:ℝ)^_ by positivity),log_pow,← exp_add,exp_le_one_iff]
  have h := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg (α := ℝ) (2*k*(k+1)+k))
  push_cast at *
  nlinarith

lemma size_cast (d) : 2*((points d).card:ℝ) = 2^d*(2^d+1) := by exact_mod_cast size d

lemma sample (ht : 0 < t) (k : ℕ) (hk : k = Nat.clog 2 t) :
    ∃ S : Finset (V k), Cover S t ∧ 2*(S.card:ℝ) ≤ allowance t * 2^k := by
  have ht' := clog_range ht
  rw [← hk] at ht'
  have h0 := slack_nn t
  by_cases he : slack t ≤ 1/2
  · obtain ⟨S,hs,hc,hcost⟩ := Covers.Sample.simple
      (points k) (flats k) (m := 2^k)
      (fun A ha => ⟨(mem_flats.mp ha).singular,(mem_flats.mp ha).card.ge⟩)
      (by positivity) ht'.1 h0 he (flat_fail ht k hk)
    refine ⟨S,⟨hs,fun A ha => hc _ (mem_flats.mpr ha)⟩,?_⟩
    push_cast at hcost
    have h1 : (t:ℝ) ≤ 2^k := by exact_mod_cast ht'.1
    refine le_of_mul_le_mul_right ?_ (show 0 < (2:ℝ)^k by positivity)
    calc
      2*(S.card:ℝ)*2^k ≤ 2*((1+4*slack t)*t*(points k).card) := by linarith
      _ = (1+4*slack t)*((t:ℝ)*(2^k+1))*2^k := by
        rw [← mul_assoc, mul_comm 2, mul_assoc, size_cast]; ring
      _ ≤ allowance t * 2^k * 2^k := by
        unfold allowance
        rw [show (1+4*slack t)*((t:ℝ)+1)*2^k*2^k =
          (1+4*slack t)*(((t:ℝ)+1)*2^k)*2^k by ring]
        gcongr 1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
  refine ⟨_,all k ht'.1,?_⟩
  have hh : (2:ℝ)^k ≤ 2*t := by exact_mod_cast ht'.2
  rw [size_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold allowance; nlinarith [Nat.cast_nonneg (α := ℝ) t])
    (by positivity)

theorem multiple (ht : 0 < t) (hu : t ≤ 2^d) :
    ∃ S : Finset (V d), Cover S t ∧ 2*(S.card:ℝ) ≤ allowance t * 2^d := by
  obtain ⟨S,hs,h⟩ := sample ht _ rfl
  obtain ⟨T,ht',he⟩ := expand hs (Nat.clog_le_of_le_pow hu)
  refine ⟨T,ht',?_⟩
  have h1 : (T.card:ℝ)*2^Nat.clog 2 t = S.card*(2:ℝ)^d := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^Nat.clog 2 t by positivity)
  rw [mul_assoc,h1,← mul_assoc,mul_right_comm (allowance t)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Polar
