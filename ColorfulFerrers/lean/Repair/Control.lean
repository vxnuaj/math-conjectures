import Repair.Support
import Repair.Transfer
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

/-- Uniform over future changes of the unsampled marginals. -/
def control (s : Finset I) (v : ∀ i, Dist (V i)) (P S : Rel V) (L : ℝ) : Prop :=
  ∀ u z, coupled w s v u z → risk u P ≤ L^2 * risk z S

theorem control_step (s : Finset I) (v : ∀ i, Dist (V i)) (P S : Rel V) (L : ℝ)
    (i : I) (hi : i ∉ s) (q : Dist (V i)) (m : ℕ)
    (hq : ∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a)
    (F : V i → (V i → Prop) → Prop) (hF : ∀ a, Monotone (F a))
    (hs : ∀ a (u v : V i → Prop), (∀ b, 0 < q.p b → (u b ↔ v b)) → (F a u ↔ F a v))
    (hc : control w (insert i s) v P S L) :
    control w s (update v i q) (extend i F P) S (L*m) := by
  intro u z c
  refine (risk_extend u P i q m hq F hF hs).trans ?_
  rw [mul_pow,mul_comm (L^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply hc
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [update_self,(c.2 i hi).2,update_self]
    rw [update_of_ne e]
    exact c.1 _ ((mem_insert.mp hj).resolve_left e)
  intro j hj
  have e : j ≠ i ∧ j ∉ s := by simpa using hj
  have a := c.2 j e.2
  simpa only [update_of_ne e.1] using a

def ready (s : Finset I) (P : Rel V) (L : ℝ) (m : ℕ) :=
  (2 * (m:ℝ)^2)^s.card * (L^2 * risk w P) < 1

theorem ready_step (s : Finset I) (P : Rel V) (L : ℝ) (m : ℕ)
    (i : I) (hi : i ∉ s) (q : Dist (V i)) (h : ready w (insert i s) P L m)
    (hq : risk (update w i q) P ≤ 2 * risk w P) :
    ready (update w i q) s P (L*m) m := by
  unfold ready at *
  rw [card_insert_of_notMem hi,pow_succ] at h
  refine lt_of_le_of_lt ?_ h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
    (by positivity)).trans_eq ?_
  ring

theorem tiny {s : Finset I} {P : Rel V} {L : ℝ} {m : ℕ} {t : ℝ}
    (hg : grain w s L) (h : ready w s P L m) (ht : 1 ≤ m*t) (hm : 0 < m) :
    L^2 * risk w P ≤ t^2 := by
  by_cases e : s = ∅
  · subst s
    have hn := grid_zero w hg P (by simpa only [ready,card_empty,pow_zero,one_mul] using h)
    rw [hn,mul_zero]; exact sq_nonneg _
  have g : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have gr : 1 ≤ 2 * (m:ℝ)^2 := by nlinarith
  have u : (m:ℝ)^2 ≤ (2 * (m:ℝ)^2)^s.card :=
    (show (m:ℝ)^2 ≤ 2 * (m:ℝ)^2 by nlinarith).trans
    (le_self_pow₀ gr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)))
  refine le_of_mul_le_mul_left ?_ (show 0 < (m:ℝ)^2 by positivity)
  rw [← mul_pow]
  exact (mul_le_mul_of_nonneg_right u (mul_nonneg (sq_nonneg _) (mass_nn _ _))).trans
    (h.le.trans (one_le_pow₀ ht))

end Ferrers.Stab
