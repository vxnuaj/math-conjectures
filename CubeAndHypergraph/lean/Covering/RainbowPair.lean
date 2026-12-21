import Covering.Rainbow

/-! Two sets of the same size can be made rainbow together.
Conditioning one of them to be rainbow only helps the other. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Law Lower
variable {C E : Type} [Fintype C] [DecidableEq C] [Fintype E]
    {r : ℕ} [Nonempty (Fin r)]

def bright (a : Multiset C) (g : C → Fin r) := flag (a.map g).Nodup

lemma basic {a : Multiset C} (ha : a.Nodup) (hr : a.card = r) :
    chance r ≤ (flat (C → Fin r)).avg (bright a) :=
  probability ⟨a,ha⟩ hr

lemma pair {a b : Multiset C} (ha : a.Nodup) (hb : b.Nodup) (hr : a.card = b.card) :
    ((flat (C → Fin r)).avg (bright a))^2 ≤
    (flat (C → Fin r)).avg (fun g => bright a g * bright b g) :=
  overlap (a:=⟨a,ha⟩) (b:=⟨b,hb⟩) hr (fun m => flag m.Nodup)

omit [Nonempty (Fin r)] in
lemma together {a b : Multiset C} (ha : a.Nodup) (hb : b.Nodup)
    (hra : a.card = r) (hrb : b.card = r) (hr : 0 < r) :
    ∃ g : C → Fin r, (a.map g).Nodup ∧ (b.map g).Nodup := by
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have h := pair (r:=r) ha hb (hra.trans hrb.symm)
  have hp := (chance_pos hr).trans_le (basic ha hra)
  by_contra! bad
  have hn : (flat (C → Fin r)).avg (fun g => bright a g * bright b g) ≤ 0 := by
    apply Law.le
    intro g
    by_cases hu : (a.map g).Nodup
    · simp [bright,flag,bad g hu]
    simp [bright,flag,hu]
  exact (not_lt.mpr (h.trans hn)) (pow_pos hp _)

omit [Fintype C] [DecidableEq C] [Nonempty (Fin r)] in
lemma self_bright (a : Multiset C) (g : C → Fin r) :
    bright a g * bright a g = bright a g := by
  simp only [bright,flag]
  split <;> norm_num

lemma contribution (hr : 2 ≤ r) {a b : Multiset C} (ha : a.Nodup) (hra : a.card = r)
    {y m : ℕ} (hy : y ≤ m) (hp : 0 < y → b.Nodup ∧ b.card = r)
    (hm : b ≠ a → 2*y ≤ m) :
    2*chance r * (flat (C → Fin r)).avg (bright a) * y ≤
      (flat (C → Fin r)).avg (fun g => bright a g * bright b g) * m := by
  let p := (flat (C → Fin r)).avg (bright a)
  have h : chance r ≤ p := basic ha hra
  have h' : 0 < chance r := chance_pos (by omega)
  have hn : 0 < p := h'.trans_le h
  by_cases hba : b=a
  · subst b
    simp_rw [self_bright]
    change 2*chance r*p*y ≤ p*m
    have hx : (y:ℝ) ≤ m := by exact_mod_cast hy
    apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2*chance r*p)).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [chance_half hr]) (by positivity)
  by_cases hz : y=0
  · rw [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg (Law.nn _ fun _ => mul_nonneg (flag_nn _) (flag_nn _)) (by positivity)
  obtain ⟨hb,hrb⟩ := hp (by omega)
  have hm' : 2*(y:ℝ) ≤ m := by exact_mod_cast hm hba
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair (r:=r) ha hb (hra.trans hrb.symm))
    (Nat.cast_nonneg _))
  change 2*chance r*p*y ≤ p^2*m
  calc
    _ = chance r*p*(2*y) := by ring
    _ ≤ p*p*m := by gcongr
    _ = _ := by ring

end Covers.Partite
