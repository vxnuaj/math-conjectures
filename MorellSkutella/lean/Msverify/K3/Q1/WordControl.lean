/-
Hard ordered words and exact symbolic controls. The graph checks
cover tied demands, parallel arcs, an internal terminal, and a
nonempty designated-cut input, including a target-zero slot.
-/
import Msverify.K3.Q1.PivotRows
import Msverify.K3.Q1.GraphControl
import Msverify.K3.Q1.CutControl
import Msverify.K3.Q1.Maxima
import Msverify.K3.Q1.TableChecks

namespace Msverify.K3.Q1.Word.Control
open Shape
noncomputable section

def p : Parameters := ⟨11/12,11/12,by norm_num,le_rfl,by norm_num⟩
def i (n : ℕ) (k : EntryKind) : Slot ℕ := .inr (.entry (n,k))
def o (n : ℕ) (e : ExitKind) : Slot ℕ := .inr (.exit (n,e))

def hard : Shape ℕ := ⟨p,false,false,fun _ => true,
  [i 0 .a3,o 1 .mid,i 2 .b1,o 3 .mid,i 4 .a3,o 5 .mid,
   i 6 .b1,i 7 .b1,o 8 .mid,i 9 .a3]⟩

def lastThree : List (Block ℕ) :=
  [⟨[(3,.mid)],[(4,.a3)],by simp⟩,
   ⟨[(5,.mid)],[(6,.b1),(7,.b1)],by simp⟩,
   ⟨[(8,.mid)],[(9,.a3)],by simp⟩]

theorem hard_interval : ListInfix (segment lastThree) hard.retained :=
  ⟨[.entry (0,.a3),.exit (1,.mid),.entry (2,.b1),.exit (3,.mid)],[],rfl⟩

theorem hard_count : hard.valid ∧ hard.balance = 4 ∧ hard.violation := by
  norm_num [valid,violation,hard,Shape.I,balance,sourceBalance,terminalCount,nstar,
    i,o,raw,stars,atomRaw,atomStars,EntryKind.target,ExitKind.units]

theorem hard_score : hard.p.C - internalScore hard.p hard.pc lastThree = -(1/12 : ℝ) := by
  norm_num [hard,p,Parameters.C,internalScore,increment,ordinaryCost,ExitKind.cost,
    lastThree,run,RunCounts.ordinaryScore,RunCounts.feature,RunCounts.target,
    RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,RunCounts.targetTwoFerries,
    RunCounts.targetThreeAnchors,max_def]

/-- Physical unit c=12. The last three runs alone have RHS −12. -/
theorem hard_weights :
    ∃ L : List (ℝ × Form ℕ), (∀ a ∈ L, 0 ≤ a.1 ∧ hard.Pivot a.2) ∧
      ∀ y, (L.map (fun a => a.1 * physical 12 a.2 y)).sum = -12 := by
  have h := (segment_rows hard_interval).internal hard_interval
  rw [hard_score] at h
  have hw := (h.pivots (by simp [hard])).physical_weights (show (0 : ℝ) < 12 by norm_num)
  rw [show -(12 : ℝ)^2 * (1/12) = -12 by norm_num] at hw
  exact hw

def left : Block ℕ := ⟨[],[(0,.a3)],by simp⟩
def right : Block ℕ := ⟨[(1,.star)],[(2,.b1)],by simp⟩

def test (P : Parameters) : Shape ℕ :=
  ⟨P,true,false,fun k => decide (k.val ≠ 2),[i 0 .a3,o 1 .star,i 2 .b1]⟩

def cutPair (P : Parameters) : Pack (test P) where
  blocks := [left,right]
  tail := []
  expands := rfl
  separated := by simp [RunCompression.separated,right]

theorem test_count (P : Parameters) :
    (test P).valid ∧ (test P).balance = 3 ∧ (test P).violation := by
  norm_num [valid,violation,test,Shape.I,balance,sourceBalance,terminalCount,nstar,
    i,o,raw,stars,atomRaw,atomStars,EntryKind.target,ExitKind.units]

theorem ordinary_pair (P : Parameters) :
    internalScore P true [left,right] = 3 + P.alpha - P.beta := by
  norm_num [internalScore,increment,ordinaryCost,ExitKind.cost,left,right,run,
    RunCounts.ordinaryScore,RunCounts.feature,RunCounts.target,RunCounts.ferries,
    RunCounts.anchors,RunCounts.baseScore,RunCounts.targetTwoFerries,
    RunCounts.targetThreeAnchors]
  rw [max_eq_right (by linarith [P.beta_pos])]
  ring

theorem open_pair (P : Parameters) :
    threadScore P true [] left [right] = 3 + P.alpha + P.beta - P.beta^2 := by
  norm_num [threadScore,preOpenScore,internalScore,openedInc,threadCost,ExitKind.cost,
    ExitKind.thirdCap,left,right,run,RunCounts.openScore,RunCounts.feature,RunCounts.target,
    RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,RunCounts.targetTwoFerries,
    RunCounts.targetThreeAnchors]
  ring

/-- Ordinary score of the full suffix exceeds its boundary exactly
when β < 1/2. The star is strictly inside the open segment. -/
theorem ordinary_gap (P : Parameters) :
    (test P).H < internalScore P true [left,right] ↔ P.beta < 1/2 := by
  rw [ordinary_pair]
  norm_num [test,H,terminalWeight]
  constructor <;> intro h <;> linarith

theorem open_weights (P : Parameters) :
    P.beta^2 - 1 < 0 ∧ (test P).Weighted (fun _ => P.beta^2 - 1) := by
  have h := (cutPair P).open_suffix (l := []) (b := left) (r := [right]) ⟨[],rfl⟩
  have hsig : P.beta^2 - 1 < 0 := by nlinarith [P.beta_pos,P.beta_lt_one]
  refine ⟨hsig,(h.congr ?_).pivots (by simp [test])⟩
  intro y
  change pc1ThreadBoundary P _ _ _ -
    (threadScore P true [] left [right] - threadCost P true []) = _
  rw [open_pair]
  norm_num [pc1ThreadBoundary,terminalWeight,test,threadCost]
  ring

/-- A second, sparse certificate on the same three slots.
It uses the first entry, its pair box, third conservation, the
zero box on the star and the implicit lower box at the last entry. -/
theorem sparse (P : Parameters) :
    P.beta - 1 < 0 ∧ (test P).Weighted (fun _ => P.beta - 1) := by
  have hi : i 0 .a3 ∈ (test P).word := by simp [test]
  have ho : o 1 .star ∈ (test P).word := by simp [test]
  have hr : i 2 .b1 ∈ (test P).word := by simp [test]
  have r := (Weighted.single (Pivot.entry hi)).add (.single (.pair hi))
  have c := (Weighted.single (Pivot.star ho)).add (.single (.low hr .third))
  refine ⟨sub_neg.mpr P.beta_lt_one,?_⟩
  apply ((r.add c).add (.single (.endRow .third))).congr
  intro y
  norm_num [test,i,o,net,signed,slack,key,width,finish,credit,start,
    EntryKind.isAnchor,EntryKind.target]
  ring

/-- The two one-run scores are below C. For β≥1/2 the
two-run suffix score and the trailing singleton also respect h. -/
theorem no_ordinary_overflow (P : Parameters) (h : 1/2 ≤ P.beta) :
    internalScore P true [left] ≤ P.C ∧
    internalScore P true [right] ≤ P.C ∧
    internalScore P true [left,right] ≤ P.C ∧
    internalScore P true [right] ≤ (test P).H ∧
    internalScore P true [left,right] ≤ (test P).H := by
  have hh := le_of_not_gt (mt (ordinary_gap P).mp (not_lt.mpr h))
  have hl : internalScore P true [left] = 3 + P.alpha := by
    norm_num [internalScore,left,run,RunCounts.ordinaryScore,RunCounts.feature,
      RunCounts.target,RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,
      RunCounts.targetTwoFerries,RunCounts.targetThreeAnchors]
    exact .inr P.beta_nonneg
  have hr : internalScore P true [right] = 1 := by
    norm_num [internalScore,right,run,RunCounts.ordinaryScore,RunCounts.feature,
      RunCounts.target,RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,
      RunCounts.targetTwoFerries,RunCounts.targetThreeAnchors]
  refine ⟨?_,?_,?_,?_,hh⟩ <;>
    norm_num [Parameters.C,H,test,terminalWeight] <;>
    linarith [P.alpha_pos,P.beta_pos,ordinary_pair P]

/-- A literal allowed target-zero entry with nonzero third mass. -/
def omittedOnly (P : Parameters) : Shape ℕ :=
  ⟨P,false,false,fun k => decide (k.val = 2),[.inl 0]⟩

def Z : Flows ℕ := fun k _ => if k.val = 2 then 1 else 0

theorem omission (P : Parameters) :
    (omittedOnly P).Full Z ∧
    net (omittedOnly P).word (Z 2) = 1 ∧ (omittedOnly P).retained = [] := by
  have hx : ∀ i, 0 ≤ Z i 0 ∧ Z i 0 ≤ (omittedOnly P).demand i := by
    intro k
    fin_cases k <;> norm_num [Z,demand,omittedOnly] <;>
      linarith [P.alpha_pos,P.beta_pos]
  refine ⟨?_,by norm_num [omittedOnly,net,signed,Z],rfl⟩
  constructor
  · intro t ht
    simp [omittedOnly] at ht
    subst t
    exact hx
  · simp [omittedOnly]
  · simp [omittedOnly]
  · simp [omittedOnly]
  · intro l r he k
    have h : l = [] ∨ l = [.inl 0] := by
      cases l with
      | nil => exact .inl rfl
      | cons t l =>
        simp [omittedOnly] at he
        simp [he.1,he.2.1]
    rcases h with rfl | rfl
    · simp [net,debit,omittedOnly]
      exact (hx k).1.trans (hx k).2
    · simpa [net,signed,debit,omittedOnly] using hx k
  · intro k
    fin_cases k <;> norm_num [omittedOnly,net,signed,debit,credit,Z,demand]

/-- Arbitrarily long pre-star prefixes. The first B1 has no gap.
Each further B1 follows one thin exit. -/
def unitRun : RunCounts := ⟨0,0,0,1,0⟩
def firstStep : PC1OrderedStep := ⟨⟨0,0,false⟩,unitRun,by decide⟩
def nextStep : PC1OrderedStep := ⟨⟨1,0,false⟩,unitRun,by decide⟩
def stable (P : Parameters) : PC1State := ⟨1,1+P.beta,1,false⟩

theorem long_prefix (P : Parameters) (n : ℕ) :
    PC1Execution P (firstStep :: List.replicate n nextStep) (stable P) := by
  have hq : unitRun.ordinaryScore P = 1 := by
    norm_num [unitRun,RunCounts.ordinaryScore,RunCounts.feature,RunCounts.target,
      RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,RunCounts.targetTwoFerries,
      RunCounts.targetThreeAnchors]
  have hr : unitRun.openScore P = 1 + P.beta := by
    norm_num [unitRun,RunCounts.openScore,RunCounts.feature,RunCounts.target,
      RunCounts.ferries,RunCounts.anchors,RunCounts.baseScore,RunCounts.targetTwoFerries,
      RunCounts.targetThreeAnchors]
  have ht : unitRun.target = 1 := rfl
  induction n with
  | zero =>
    have he := (PC1Execution.initial (p := P)).snoc firstStep
    have hs : pc1Step P pc1InitialState firstStep.gap firstStep.run = stable P := by
      norm_num [pc1Step,firstStep,stable,pc1InitialState,PC1Gap.raw,
        PC1Gap.ordinaryCost,PC1Gap.openCost,hq,hr,ht]
    rw [hs] at he
    exact he
  | succ n ih =>
    have he := ih.snoc nextStep
    have hs : pc1Step P (stable P) nextStep.gap nextStep.run = stable P := by
      norm_num [pc1Step,nextStep,stable,PC1Gap.raw,
        PC1Gap.ordinaryCost,PC1Gap.openCost,hq,hr,ht]
    rw [hs] at he
    simpa [List.replicate_succ'] using he

end
end Msverify.K3.Q1.Word.Control
