import SharpCoefficient
import LabelCapacity

/-! Recover one law satisfying every label, every individual mean, and
the full entropy budget. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ} {q : Finset I → ℝ}

def loss (n : κ → ℕ) (j : κ) := ∑ i ∈ univ.erase j, log (Bits.factor (n i))

def sized (tag : I → κ) (n : κ → ℕ) := ∀ j, (byLabel tag j).card ≤ n j

theorem lawBound (j : κ) (hn : sized tag n) (hw : Cuts S w) (t : Tree univ F)
    (h : exactOn S w z univ F) (m : quota tag z d) (g : I → ℤ → ℝ) :
    0 < ∑ X ∈ assigned tag z d F, Assignment.reward bit g X ∧
    budget S w z F - loss n j + Assignment.target (fun _ => two) (bern z) g ≤
      log (∑ X ∈ assigned tag z d F, Assignment.reward bit g X) := by
  have p : 0 < ∏ i ∈ univ.erase j, Bits.factor (n i) := prod_pos fun _ _ => Bits.factorPos _
  have v := Stable.sharpCoefficient j (N := n) (quotaTotal m) (rewardStable t z tag g)
    (fun _ _ => exp_pos _) (capacity hw t h m g) (exp_pos _)
    (fun X _ i => (card_le_card (filter_subset_filter _ (subset_univ X))).trans (hn i))
  have a : 0 < ∑ X ∈ assigned tag z d F, Assignment.reward bit g X :=
    pos_of_mul_pos_right ((exp_pos _).trans_le v) p.le
  refine ⟨a,?_⟩
  unfold assigned at a ⊢
  have e := log_le_log (exp_pos _) v
  rw [log_exp,earned,log_mul p.ne' a.ne',log_prod (fun i _ => (Bits.factorPos _).ne')] at e
  unfold loss
  linarith only [e]

theorem realize (j : κ) (hn : sized tag n) (hw : Cuts S w) (t : Tree univ F)
    (h : exactOn S w z univ F) (m : quota tag z d) :
    ∃ q, OnSet (assigned tag z d F) q ∧
      (∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i) ∧
      budget S w z F - loss n j ≤ Hfin (assigned tag z d F) q :=
  Assignment.realize (bernLaw z) (lawBound j hn hw t h m)

omit [DecidableEq I] [Fintype I] in
theorem constLoss (N : ℕ) (j : κ) :
    loss (fun _ => N) j = ((Fintype.card κ - 1:ℕ):ℝ) * log (Bits.factor N) := by
  rw [loss,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]

omit [DecidableEq I] [Fintype I] in
theorem lossLe (j : κ) (h : 0 < N) : loss (fun _ => N) j ≤ Assignment.cost (Fintype.card κ) N := by
  have l := log_le_log (Bits.factorPos _) (Bits.factorBound h)
  rw [log_sqrt (by positivity)] at l
  rw [constLoss,Assignment.cost,div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (Fintype.card κ - 1))).trans_eq (by ring)

end Mass.Hierarchy
