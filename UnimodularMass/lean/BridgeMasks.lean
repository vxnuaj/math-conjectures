import HeightProcedure
import BalancedSlots
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
open Info
variable {h m : ℕ} {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L : ℝ} {q : Labels h m → ℝ}

def unsigned (h m : ℕ) (_j : Fin m) (a : Label h) : Param h := fun i => bit a i

theorem unitWidth (j : Fin m) : Bridge.width (unsigned h m j) := by
  intro a b i
  unfold unsigned bit
  split_ifs <;> norm_num

theorem allSlots (hc : Cuts S w) (z : Param (h*m)) (j : Fin m) :
    OnSet univ (probs z S w j) := lawOn (slots hc z j) (by simp)

theorem allEntropy (hc : Cuts S w) (z : Param (h*m)) (j : Fin m) :
    Hfin (options z S j) (probs z S w j) = Hfin univ (probs z S w j) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [(slots hc z j).off i hi]

theorem actualDeviation (hc : Cuts S w) (hp : Matching z S w univ q L) (x : Labels h m)
    (i : Fin h) : Bridge.deviation (probs z S w) (unsigned h m) x i =
      Repair.row (mask x) i - Repair.goal univ q mask i := by
  rw [Repair.goalEq,Bridge.deviation,Pi.sub_apply,Bridge.total,Finset.sum_apply,Finset.sum_apply]
  refine congrArg (Repair.row (mask x) i - ·) (sum_congr rfl fun j _ => ?_)
  rw [Bridge.meanApply]
  exact sumLaw hp.law (allSlots hc z j) (hp.matchAt j) (fun a => (bit a i:ℝ))

theorem bridgeInitial (hh : 0 < h) (z : Param (h*m)) (hc : Cuts S w) :
    ∃ q : Labels h m → ℝ, Matching z S w univ q (Bridge.bonus h m) ∧
      Repair.error univ q (Repair.goal univ q mask) mask ≤ 3*(h:ℝ)^2 := by
  obtain ⟨q,hq,matchAt,_,d,c⟩ := Bridge.couple (X := unsigned h m) hh
    (allSlots hc z) (fun j => unitWidth j)
  have hp : Matching z S w univ q (Bridge.bonus h m) :=
    ⟨hq,matchAt,by simp only [allEntropy hc]; exact sub_le_iff_le_add.mpr c⟩
  refine ⟨q,hp,?_⟩
  simpa only [actualDeviation hc hp,Repair.error,Repair.loss] using d

def bridgeEdits (h : ℕ) := 6*(h:ℝ)^2*((h:ℝ)-1)

theorem bridgeProcedure (hh : 0 < h) : Procedure h m (Bridge.bonus h m) (bridgeEdits h) := by
  intro l u b z hz S w hc av
  obtain ⟨q,hq,dev⟩ := bridgeInitial (m := m) hh z hc
  obtain ⟨D,d⟩ := correctFrom hh hz hc av hq dev
  rw [show bridgeEdits h = 2*((h:ℝ)-1)*(3*(h:ℝ)^2) by unfold bridgeEdits; ring]
  exact assembleAt hz hc hq d
end Mass.Tables
