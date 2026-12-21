import DummySlots
import ChoiceStability
noncomputable section
open Finset Real
namespace Mass.Dummy
open Info
variable {J β : Type} [Fintype J] [Fintype β] [DecidableEq β]
    {p : J → β → ℝ} {S : J → Finset β}

def oneHot (_ : J) (y a : β) := if y = a then 1 else (0:ℕ)

def number (x : J → β) (a : β) : ℝ := ∑ j, if x j = a then 1 else 0

def dev (p : J → β → ℝ) (x : J → β) : ℝ :=
  ∑ a, |number x a - mass p a|

theorem numbers (x : J → β) : ∑ a, number x a = (Fintype.card J:ℝ) := by
  unfold number
  rw [sum_comm]
  simp

omit [Fintype J] in
theorem hotTotal (j : J) (s : Finset β) : Stable.total s (oneHot j) 1 := by
  intro x _
  simp [oneHot]

theorem hotAvg (hp : ∀ j, OnSet (S j) (p j)) :
    Assignment.averages (domain S p) (laws p) oneHot (target p) := by
  intro a
  rw [← total hp a,mass]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : a ∈ domain S p i
  · simp [oneHot,e]
  simp [oneHot,e,(augmented hp i).off _ e]

omit [Fintype J] [Fintype β] in
theorem hotBound (j : J) (a b : β) : oneHot j a b ≤ 1 := by
  unfold oneHot; split <;> decide

def realPart (p : J → β → ℝ) (x : Slots p → β) := fun j : J => x (.inl j)

def fakePart (p : J → β → ℝ) (x : Slots p → β) (i : Fin (extra p)) := x (.inr i)

theorem augmentedSplit (p : J → β → ℝ) (x : Slots p → β)
    (hx : Assignment.counts oneHot x = target p) (a : β) :
    number (realPart p x) a + number (fakePart p x) a = (target p a:ℝ) := by
  rw [← hx,Assignment.counts,Fintype.sum_sum_type]
  simp only [oneHot,number,realPart,fakePart,Nat.cast_sum,Nat.cast_add,
    apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero,Nat.cast_one]
  rfl

theorem deviations (hp : ∀ j, OnSet (S j) (p j)) (x : Slots p → β)
    (hx : Assignment.counts oneHot x = target p) :
    dev p (realPart p x) ≤ 2*(extra p:ℝ) := by
  have b (a : β) (_ : a ∈ univ) : |number (realPart p x) a - mass p a| ≤
      gap p a + number (fakePart p x) a := by
    have nn : 0 ≤ number (fakePart p x) a := sum_nonneg fun _ _ => by split <;> norm_num
    rw [show number (realPart p x) a - mass p a = gap p a - number (fakePart p x) a by
      unfold gap; linarith only [augmentedSplit p x hx a]]
    simpa [abs_of_nonneg (gapNN p a),abs_of_nonneg nn] using
      abs_sub (gap p a) (number (fakePart p x) a)
  have v := sum_le_sum b
  rw [sum_add_distrib,gapSum hp,numbers,Fintype.card_fin,← two_mul] at v
  exact v

variable [DecidableEq J] [Nonempty β]

theorem withDummies (hn : 0 < Fintype.card J) (hp : ∀ j, OnSet (S j) (p j)) :
    ∃ q, OnSet (Assignment.exactSet (domain S p) oneHot (target p)) q ∧
      (∀ i, push (Assignment.exactSet (domain S p) oneHot (target p)) q (fun x => x i) =
        laws p i) ∧
      Assignment.entropy (domain S p) (laws p) -
        Assignment.cost (Fintype.card β) (Fintype.card (Slots p)) ≤
        Hfin (Assignment.exactSet (domain S p) oneHot (target p)) q := by
  have pos : 0 < Fintype.card (Slots p) := by
    rw [Fintype.card_sum]; omega
  exact Assignment.couple pos (augmented hp) (fun i => hotTotal _ _)
    (fun j a _ b => hotBound j a b)
    (fun i => Assignment.linear (lawMember (augmented hp i)) (hotTotal _ _)) (hotAvg hp)
end Mass.Dummy
