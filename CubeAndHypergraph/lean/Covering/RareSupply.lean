import Covering.RareCapacity
import Covering.Three

/-! Thresholds for the two samples. The smaller threshold tolerates
the loss of a squared change count and a factor r. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I]
    {q d l a b t r : ℕ} {g : Bool}

lemma change_pos (q d : ℕ) : 1 ≤ factor q d := by unfold factor; omega

lemma change_size (hd : 1 ≤ d) (hq : 1 ≤ q) : factor q d ≤ 4*d*q := by
  unfold factor
  nlinarith

lemma room (hd : 1024 ≤ d) : 16*d^6 ≤ 2^(d-3) := by
  have h : 128*16^16 ≤ d^10 :=
    le_trans (by norm_num : 128*16^16 ≤ (1024:ℕ)^10) (Nat.pow_le_pow_left hd _)
  have he : d^16 ≤ 16^16*2^d :=
    (bin_lower (by omega : 16 ≤ d)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^16*2^3 by norm_num)
  calc
    _ = (128*16^16)*d^6 := by ring
    _ ≤ d^10*d^6 := Nat.mul_le_mul_right _ h
    _ = d^16 := by ring
    _ ≤ _ := he.trans_eq (by rw [mul_assoc,← pow_add,show 3+(d-3)=d by omega])

lemma spare (hr : 64 ≤ r) (hd : 16*r ≤ d) (hl : l ≤ 1) (ht : t ≤ d^3) :
    t ≤ 2^(d-l) := by
  have hd' : 1024 ≤ d := by omega
  exact ht.trans ((Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 3 ≤ 6)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
      ((room hd').trans (Nat.pow_le_pow_right (by decide) (by omega)))))

lemma threshold_size (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : t ≤ d^3) : r*(factor q d)^2*t ≤ number q d l := by
  calc
    _ ≤ d*(4*d*q)^2*d^3 := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (change_size (by omega) (by omega)) 2)) ht
    _ = 16*d^6*q^2 := by ring
    _ ≤ q^(d-3)*q^2 := Nat.mul_le_mul_right _ ((room (by omega)).trans
      (Nat.pow_le_pow_left hq _))
    _ ≤ q^(d-l) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))

def goal (r q d l : ℕ) : ℝ := (1-2*err r)*(number q d l:ℝ)
def fallback (r q d l : ℕ) : ℝ := err r*(number q d l:ℝ)/(factor q d:ℝ)^2

lemma meets_thresholds (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : t ≤ d^3) : (t:ℝ) ≤ fallback r q d l ∧ (t:ℝ) ≤ goal r q d l := by
  have hh : (r:ℝ)*(factor q d:ℝ)^2*t ≤ number q d l := by
    exact_mod_cast threshold_size hr hd hq hl ht
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hf : (1:ℝ) ≤ (factor q d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast change_pos q d)
  have he : (t:ℝ) ≤ fallback r q d l := by
    rw [fallback,le_div_iff₀ (by linarith : (0:ℝ) < (factor q d:ℝ)^2),err,
      one_div,inv_mul_eq_div,le_div_iff₀ rp]
    linarith only [hh]
  refine ⟨he,he.trans ?_⟩
  have := err_pos hr
  unfold fallback goal
  apply le_trans (div_le_self (by positivity) hf)
  gcongr
  linarith [err_low hr]

variable [NeZero q]
lemma stock (hr : 64 ≤ r) (hd : 16*r ≤ d) (hl : l ≤ 1) (ht : t ≤ d^3)
    (ha : 2 ≤ a) (ha' : 2 ≤ q-a) (hg : g=true → 2*d ≤ a ∧ 2*d ≤ q-a)
    (hb : ∀ (D : Finset I) (x : I → Fin q), D.card=d →
      (1-err r)*(number q d l:ℝ) ≤ (central a b g D x l).card) :
    supply I q d a b l t g (goal r q d l) (fallback r q d l) := by
  intro D x he
  have hd' : l ≤ d := by omega
  have hp : a < q := by omega
  have hs := spare hr hd hl ht
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (idle_count hp g D x l)
    rw [he]
    exact hs.trans (capacity hd' ha' fun h => (hg h).2)
  · apply le_trans _ (active_count hp g D x l)
    rw [he]
    exact hs.trans (capacity hd' ha fun h => (hg h).1)
  apply le_trans _ (hb D x he)
  have h : (0:ℝ) < factor q d := Nat.cast_pos.mpr (change_pos ..)
  unfold goal fallback
  rw [mul_div_cancel₀ _ (by positivity : (factor q d:ℝ)^2 ≠ 0)]
  linarith

theorem plain_stock (I : Type) [DecidableEq I] [Fintype I]
    (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 4 ≤ q) (hl : l ≤ 1) (ht : t ≤ d^3) :
    supply I q d 2 (2*r*d/q) l t false (goal r q d l) (fallback r q d l) := by
  apply stock hr hd hl ht (by omega) (by omega) (by simp)
  intro D x he
  subst d
  refine central_count (by omega) (by omega) hr ?_ x
  rw [show r*D.card*2=2*r*D.card by ring]
  exact (Nat.lt_mul_div_succ _ (by omega : 0 < q)).le.trans_eq (by ring)

theorem coded_stock (I : Type) [DecidableEq I] [Fintype I]
    (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : d^3 ≤ q) (hl : l ≤ 1) (ht : t ≤ d^3) :
    supply I q d (2*d) 0 l t true (goal r q d l) (fallback r q d l) := by
  have he : 4*d ≤ q := le_trans (by rw [pow_succ]; nlinarith) hq
  apply stock hr hd hl ht (by omega) (by omega) (by intros; omega)
  intro D x h
  apply le_trans _ (Nat.cast_le.mpr ((idle_count (by omega : 2*d < q) true D x l).trans
    (card_le_card (anchors_central ..))))
  rw [h,number,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (distinct_mass hr hd hq _) (by positivity)

end Cube.Rare
