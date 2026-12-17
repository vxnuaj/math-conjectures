import Msverify.K3.Independent.FiniteExact

namespace Msverify.K3.Game

open Finset C1

/-- Finite grid with the maximum demand equal to N. -/
def passes (k N R : ℕ) : Bool :=
  decide (∀ z : Fin k → Fin (N+1), (∀ i, 0 < (z i).val) →
    univ.sup (fun i => (z i).val) = N → checkVector (fun i => (z i).val) R = true)

def score (k N : ℕ) : ℕ :=
  Nat.findGreatest (fun R => passes k N R = false) (k*N)

variable {k n N R : ℕ}

theorem passes_iff (k N R : ℕ) :
    passes k N R = true ↔
      ∀ z : Fin k → ℕ, (∀ i, 0 < z i) → univ.sup z = N → Strict z R := by
  rw [passes,decide_eq_true_eq]
  constructor
  · intro h z hp hz
    let f : Fin k → Fin (N+1) :=
      fun i => ⟨z i,Nat.lt_succ_of_le ((le_sup (f := z) (mem_univ i)).trans_eq hz)⟩
    exact (decision z R).mp (h f hp hz)
  intro h z hp hz
  exact (decision _ R).mpr (h _ hp hz)

theorem fails_iff (k N R : ℕ) :
    passes k N R = false ↔
      ∃ z : Fin k → ℕ, (∀ i, 0 < z i) ∧ univ.sup z = N ∧ checkVector z R = false := by
  rw [← Bool.not_eq_true,passes_iff]
  simp only [← decision]
  push Not
  simp

theorem high (k N : ℕ) : passes k N (k*N+1) = true := by
  apply (passes_iff ..).mpr
  intro d hd hm
  obtain ⟨t,hc⟩ := labeling d
  apply sufficient hc
  have hex (i : Fin k) : ∃ a, t a = i := by
    obtain ⟨a,ha⟩ := card_pos.mp ((hc i).symm ▸ hd i :
      0 < (univ.filter fun a => t a = i).card)
    exact ⟨a,(mem_filter.mp ha).2⟩
  choose f hf using hex
  have hsum : (∑ i, d i) ≤ k*N := by
    calc
      _ ≤ ∑ _i : Fin k, N := sum_le_sum fun i h => (le_sup (f := d) h).trans_eq hm
      _ = _ := by simp
  intro L
  refine ⟨f,hf,?_⟩
  induction L with
  | nil => exact .free _
  | cons E L ih =>
    refine .step ih ?_ (fun _ => Or.inl rfl)
    have he : E.card ≤ k*N := (card_le_univ E).trans (by simpa using hsum)
    have hw : 0 ≤ weight d E f := sum_nonneg (fun i _ => by split <;> simp)
    have hu : weight d E f ≤ ∑ i, (d i : ℤ) :=
      sum_le_sum (fun i _ => by split <;> simp)
    have hsum' : (∑ i, (d i : ℤ)) ≤ ((k*N : ℕ) : ℤ) := by exact_mod_cast hsum
    rw [abs_lt]; constructor <;> omega

theorem above (k N : ℕ) : passes k N (score k N + 1) = true := by
  have hl : score k N ≤ k*N := Nat.findGreatest_le _
  rcases hl.eq_or_lt with he|he
  · rw [he]
    exact high k N
  have hh : ¬ passes k N (score k N + 1) = false :=
    Nat.findGreatest_is_greatest (P := fun r => passes k N r = false)
      (Nat.lt_succ_self _) he
  simpa using hh

theorem zero [NeZero k] (hN : 0 < N) : passes k N 0 = false := by
  apply (fails_iff ..).mpr
  have ht : (univ : Finset (Fin k)).sup (fun _ => N) = N :=
    le_antisymm (Finset.sup_le (fun _ _ => le_rfl)) (le_sup (f := fun _ => N) (mem_univ 0))
  refine ⟨fun _ => N,fun _ => hN,ht,?_⟩
  rw [← Bool.not_eq_true,vector_iff]
  rintro ⟨t,_,win⟩
  obtain ⟨f,_,hr⟩ := win [∅]
  cases hr with
  | step _ fit _ => exact (abs_nonneg _).not_gt (by simpa using fit)

theorem below [NeZero k] (hN : 0 < N) : passes k N (score k N) = false :=
  Nat.findGreatest_spec (P := fun R => passes k N R = false) (Nat.zero_le _) (zero hN)

end Msverify.K3.Game
