import AssignmentCapacity
noncomputable section
open Finset Real
namespace Mass.Assignment
open Stable
variable {ι β J : Type} [Fintype ι] [Fintype J] [DecidableEq J] [DecidableEq ι] [Nonempty ι]
  {S : J → Finset β} {v : J → β → ι → ℕ} {p : J → β → ℝ} {b : ι → ℕ} {d : J → ℕ}

def exactSet (S : J → Finset β) (v : J → β → ι → ℕ) (b : ι → ℕ) :=
  (Fintype.piFinset S).filter fun x => counts v x = b

def cost (q n : ℕ) := ((q-1:ℕ) : ℝ)/2 * log (2*n)

theorem logTarget (hn : 0 < Fintype.card J) (hp : ∀ j, OnSet (S j) (p j))
    (ht : ∀ j, total (S j) (v j) (d j)) (hd : ∀ j, ∀ y ∈ S j, ∀ i, v j y i ≤ 1)
    (hs : ∀ j, everyWeight (S j) (v j)) (hav : averages S p v b) (g : J → β → ℝ) :
    0 < ∑ x ∈ exactSet S v b, reward id g x ∧
    entropy S p - cost (Fintype.card ι) (Fintype.card J) + target S p g ≤
      log (∑ x ∈ exactSet S v b, reward id g x) := by
  have m := coefficient (assignmentTotal hp hav ht) (rewardStable hs g)
    (fun x _ => exp_pos _) (rewardCap hp hav g) (exp_pos _) hn (assignmentBound hd)
  have pos : 0 < (∑ x ∈ exactSet S v b, reward id g x) :=
    pos_of_mul_pos_right ((exp_pos _).trans_le m) (by positivity)
  refine ⟨pos,?_⟩
  unfold exactSet at pos
  have t := log_le_log (exp_pos _) m
  rw [log_exp,log_mul (by positivity) pos.ne',log_pow,log_sqrt (by positivity)] at t
  unfold cost exactSet
  linarith

/-- The fixed-count assignment lemma. Each option can contribute to several labels.
The witness realizes every option probability, including zero masses. -/
theorem couple [DecidableEq β] (hn : 0 < Fintype.card J) (hp : ∀ j, OnSet (S j) (p j))
    (ht : ∀ j, total (S j) (v j) (d j)) (hd : ∀ j, ∀ y ∈ S j, ∀ i, v j y i ≤ 1)
    (hs : ∀ j, everyWeight (S j) (v j)) (hav : averages S p v b) :
    ∃ q, OnSet (exactSet S v b) q ∧
      (∀ j, Info.push (exactSet S v b) q (fun x => x j) = p j) ∧
      (∑ j, Hfin (S j) (p j)) - ((Fintype.card ι-1 : ℕ) : ℝ)/2 * log (2*(Fintype.card J:ℝ))
        ≤ Hfin (exactSet S v b) q :=
  realize hp (logTarget hn hp ht hd hs hav)
end Mass.Assignment
