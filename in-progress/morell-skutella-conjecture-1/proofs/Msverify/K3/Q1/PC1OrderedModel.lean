/-
# PC1OrderedModel.lean — all-length PC1(d) ordered-score theorem

This module connects the exact two-state recurrence of
`PC1DCombinatorics` to actual aligned word frames.  The ordinary state
is the score of a nonempty aligned suffix.  The open state is the score
of such a suffix together with an explicit run at which the group-3
terminal thread opens.  Thus the terminal hypotheses below concern
actual suffix/global certificates, not abstract upper bounds on a
recurrence.
-/
import Msverify.K3.Q1.FrameSemantics
import Msverify.K3.Q1.PC1DCombinatorics

namespace Msverify.K3.Q1

structure PC1OrderedStep where
  gap : PC1Gap
  run : RunCounts
  run_positive : 0 < run.target

namespace PC1OrderedStep

noncomputable def ordinaryIncrement
    (p : Parameters) (step : PC1OrderedStep) : ℝ :=
  step.run.ordinaryScore p - step.gap.ordinaryCost p

noncomputable def openIncrement
    (p : Parameters) (step : PC1OrderedStep) : ℝ :=
  step.run.openScore p - step.gap.openCost p

def rawIncrement (step : PC1OrderedStep) : ℤ :=
  (step.run.target : ℤ) - step.gap.raw

end PC1OrderedStep

/-- Ordinary score of a frame beginning immediately after the first
step's preceding gap. -/
noncomputable def pc1OrdinaryInternal
    (p : Parameters) : List PC1OrderedStep → ℝ
  | [] => 0
  | first :: rest =>
      first.run.ordinaryScore p +
        (rest.map (PC1OrderedStep.ordinaryIncrement p)).sum

/-- Score of a nonempty frame with an explicitly chosen run at which
the terminal group-3 thread opens.  `ordinaryBefore` may be empty. -/
noncomputable def pc1OpenInternal
    (p : Parameters)
    (ordinaryBefore : List PC1OrderedStep)
    (openFirst : PC1OrderedStep)
    (openAfter : List PC1OrderedStep) : ℝ :=
  pc1OrdinaryInternal p ordinaryBefore -
      (if ordinaryBefore = [] then 0
       else openFirst.gap.ordinaryCost p) +
    openFirst.run.openScore p +
    (openAfter.map (PC1OrderedStep.openIncrement p)).sum

def pc1RawIncrement (steps : List PC1OrderedStep) : ℤ :=
  (steps.map PC1OrderedStep.rawIncrement).sum

def pc1StarSeen (steps : List PC1OrderedStep) : Bool :=
  steps.any (fun step => step.gap.star)

namespace PC1Score

variable (p : Parameters)

theorem ordinary_singleton (step : PC1OrderedStep) :
    pc1OrdinaryInternal p [step] =
      step.run.ordinaryScore p := by
  simp [pc1OrdinaryInternal]

theorem ordinary_append_singleton
    {steps : List PC1OrderedStep} (hne : steps ≠ [])
    (step : PC1OrderedStep) :
    pc1OrdinaryInternal p (steps ++ [step]) =
      pc1OrdinaryInternal p steps -
        step.gap.ordinaryCost p +
        step.run.ordinaryScore p := by
  cases steps with
  | nil => exact (hne rfl).elim
  | cons first rest =>
      simp [pc1OrdinaryInternal,
        PC1OrderedStep.ordinaryIncrement]
      ring

theorem open_at_singleton (step : PC1OrderedStep) :
    pc1OpenInternal p [] step [] =
      step.run.openScore p := by
  simp [pc1OpenInternal, pc1OrdinaryInternal]

theorem open_after_ordinary
    {steps : List PC1OrderedStep} (hne : steps ≠ [])
    (step : PC1OrderedStep) :
    pc1OpenInternal p steps step [] =
      pc1OrdinaryInternal p steps -
        step.gap.ordinaryCost p +
        step.run.openScore p := by
  simp [pc1OpenInternal, hne]

theorem open_continue
    (ordinaryBefore : List PC1OrderedStep)
    (openFirst : PC1OrderedStep)
    (openAfter : List PC1OrderedStep)
    (step : PC1OrderedStep) :
    pc1OpenInternal p ordinaryBefore openFirst
        (openAfter ++ [step]) =
      pc1OpenInternal p ordinaryBefore openFirst openAfter -
        step.gap.openCost p +
        step.run.openScore p := by
  simp [pc1OpenInternal, PC1OrderedStep.openIncrement]
  ring

theorem raw_append_singleton
    (steps : List PC1OrderedStep) (step : PC1OrderedStep) :
    pc1RawIncrement (steps ++ [step]) =
      pc1RawIncrement steps - (step.gap.raw : ℤ) +
        step.run.target := by
  simp [pc1RawIncrement, PC1OrderedStep.rawIncrement]
  omega

theorem starSeen_append_singleton
    (steps : List PC1OrderedStep) (step : PC1OrderedStep) :
    pc1StarSeen (steps ++ [step]) =
      (pc1StarSeen steps || step.gap.star) := by
  simp [pc1StarSeen]

end PC1Score

/-- Meaning of the ordinary max-plus state. -/
def PC1OrdinaryMeaning
    (p : Parameters) (steps : List PC1OrderedStep) (L : ℝ) : Prop :=
  (steps = [] ∧ L = 0) ∨
    ∃ before suffix,
      steps = before ++ suffix ∧
      suffix ≠ [] ∧
      L = pc1OrdinaryInternal p suffix

/-- Meaning of the open-thread max-plus state. -/
def PC1OpenMeaning
    (p : Parameters) (steps : List PC1OrderedStep) (R : ℝ) : Prop :=
  (steps = [] ∧ R = 0) ∨
    ∃ before ordinaryBefore openFirst openAfter,
      steps =
        before ++ ordinaryBefore ++ openFirst :: openAfter ∧
      R =
        pc1OpenInternal p ordinaryBefore openFirst openAfter

/-- Snoc-oriented execution of the exact PC1 recurrence. -/
inductive PC1Execution (p : Parameters) :
    List PC1OrderedStep → PC1State → Prop
  | initial : PC1Execution p [] pc1InitialState
  | snoc {steps state} :
      PC1Execution p steps state →
      (step : PC1OrderedStep) →
      PC1Execution p (steps ++ [step])
        (pc1Step p state step.gap step.run)

theorem PC1Execution.ordinaryMeaning
    {p : Parameters} {steps : List PC1OrderedStep}
    {state : PC1State} (execution : PC1Execution p steps state) :
    PC1OrdinaryMeaning p steps state.ordinary := by
  induction execution with
  | initial =>
      left
      simp [pc1InitialState]
  | @snoc steps state execution step ih =>
      right
      rcases ih with ⟨hempty, hzero⟩ |
          ⟨before, suffix, hsteps, hne, hscore⟩
      · subst steps
        refine ⟨[], [step], by simp, by simp, ?_⟩
        have hcost := step.gap.ordinaryCost_nonneg p
        rw [PC1Score.ordinary_singleton]
        change max (step.run.ordinaryScore p)
            (state.ordinary - step.gap.ordinaryCost p +
              step.run.ordinaryScore p) =
          step.run.ordinaryScore p
        rw [hzero]
        exact max_eq_left (by linarith)
      · by_cases hmax :
          state.ordinary - step.gap.ordinaryCost p +
                step.run.ordinaryScore p ≤
            step.run.ordinaryScore p
        · refine ⟨steps, [step], by simp, by simp, ?_⟩
          simp [pc1Step, max_eq_left hmax,
            PC1Score.ordinary_singleton]
        · have hmax' :
            step.run.ordinaryScore p ≤
              state.ordinary - step.gap.ordinaryCost p +
                step.run.ordinaryScore p :=
            le_of_not_ge hmax
          refine ⟨before, suffix ++ [step], ?_, by simp, ?_⟩
          · rw [hsteps, List.append_assoc]
          · simp only [pc1Step, max_eq_right hmax']
            rw [hscore,
              PC1Score.ordinary_append_singleton p hne]

theorem PC1Execution.openMeaning
    {p : Parameters} {steps : List PC1OrderedStep}
    {state : PC1State} (execution : PC1Execution p steps state) :
    PC1OpenMeaning p steps state.openThread := by
  induction execution with
  | initial =>
      left
      simp [pc1InitialState]
  | @snoc steps state execution step ih =>
      right
      have hord := execution.ordinaryMeaning
      rcases ih with ⟨hempty, hzero⟩ |
          ⟨beforeR, ordinaryBefore, openFirst, openAfter,
            hstepsR, hscoreR⟩
      · subst steps
        have hLzero : state.ordinary = 0 := by
          rcases hord with ⟨_, hzeroOrd⟩ |
              ⟨before, suffix, hsplit, hne, hscore⟩
          · exact hzeroOrd
          · simp at hsplit
            exact (hne hsplit.2).elim
        refine ⟨[], [], step, [], by simp, ?_⟩
        have hg := step.gap.ordinaryCost_nonneg p
        have hG := step.gap.openCost_nonneg p
        rw [PC1Score.open_at_singleton]
        change max (step.run.openScore p)
            (max
              (state.ordinary - step.gap.ordinaryCost p +
                step.run.openScore p)
              (state.openThread - step.gap.openCost p +
                step.run.openScore p)) =
          step.run.openScore p
        rw [hzero, hLzero]
        apply max_eq_left
        exact max_le (by linarith) (by linarith)
      · by_cases houter :
          max
              (state.ordinary - step.gap.ordinaryCost p +
                step.run.openScore p)
              (state.openThread - step.gap.openCost p +
                step.run.openScore p) ≤
            step.run.openScore p
        · refine ⟨steps, [], step, [], by simp, ?_⟩
          simp [pc1Step, max_eq_left houter,
            PC1Score.open_at_singleton]
        · have houter' :
            step.run.openScore p ≤
              max
                (state.ordinary - step.gap.ordinaryCost p +
                  step.run.openScore p)
                (state.openThread - step.gap.openCost p +
                  step.run.openScore p) :=
            le_of_not_ge houter
          by_cases hinner :
              state.openThread - step.gap.openCost p +
                    step.run.openScore p ≤
                state.ordinary - step.gap.ordinaryCost p +
                    step.run.openScore p
          · rcases hord with ⟨hemptyOrd, hzeroOrd⟩ |
                ⟨beforeL, suffixL, hstepsL, hneL, hscoreL⟩
            · rw [hemptyOrd] at hstepsR
              simp at hstepsR
            · refine
                ⟨beforeL, suffixL, step, [], ?_, ?_⟩
              · rw [hstepsL, List.append_assoc]
              · have hopen :
                    step.run.openScore p ≤
                      state.ordinary -
                        step.gap.ordinaryCost p +
                        step.run.openScore p := by
                  rw [max_eq_left hinner] at houter'
                  exact houter'
                simp only [pc1Step, max_eq_left hinner,
                  max_eq_right hopen]
                rw [hscoreL,
                  PC1Score.open_after_ordinary p hneL]
          · have hinner' :
              state.ordinary - step.gap.ordinaryCost p +
                    step.run.openScore p ≤
                state.openThread - step.gap.openCost p +
                    step.run.openScore p :=
              le_of_not_ge hinner
            refine
              ⟨beforeR, ordinaryBefore, openFirst,
                openAfter ++ [step], ?_, ?_⟩
            · rw [hstepsR]
              simp [List.append_assoc]
            · have hopen :
                  step.run.openScore p ≤
                    state.openThread -
                      step.gap.openCost p +
                      step.run.openScore p := by
                rw [max_eq_right hinner'] at houter'
                exact houter'
              simp only [pc1Step, max_eq_right hinner',
                max_eq_right hopen]
              rw [hscoreR,
                PC1Score.open_continue p]

theorem PC1Execution.balance
    {p : Parameters} {steps : List PC1OrderedStep}
    {state : PC1State} (execution : PC1Execution p steps state) :
    state.balance = pc1RawIncrement steps := by
  induction execution with
  | initial => simp [pc1InitialState, pc1RawIncrement]
  | snoc prior step ih =>
      simp only [pc1Step]
      rw [ih, PC1Score.raw_append_singleton]

theorem PC1Execution.starSeen
    {p : Parameters} {steps : List PC1OrderedStep}
    {state : PC1State} (execution : PC1Execution p steps state) :
    state.starSeen = pc1StarSeen steps := by
  induction execution with
  | initial => simp [pc1InitialState, pc1StarSeen]
  | snoc prior step ih =>
      simp only [pc1Step]
      rw [ih, PC1Score.starSeen_append_singleton]

theorem exists_pc1Execution
    (p : Parameters) (steps : List PC1OrderedStep) :
    ∃ state, PC1Execution p steps state := by
  induction steps using List.reverseRecOn with
  | nil => exact ⟨pc1InitialState, .initial⟩
  | append_singleton steps step ih =>
      obtain ⟨state, execution⟩ := ih
      exact ⟨pc1Step p state step.gap step.run,
        execution.snoc step⟩

/-- Exact score-level PC1D model.  Every frame bound quantifies over an
actual infix or suffix of the word. -/
structure PC1ScoreModel (p : Parameters) where
  terminal1Inside : Bool
  terminal2Inside : Bool
  terminal3Inside : Bool
  steps : List PC1OrderedStep
  trailing : PC1Gap
  separated :
    ∀ {before step after},
      steps = before ++ step :: after →
      before ≠ [] →
      1 ≤ step.gap.raw
  unique_star :
    ∀ {before step after},
      steps = before ++ step :: after →
      pc1StarSeen before = false ∨ step.gap.star = false
  trailing_unique :
    pc1StarSeen steps = false ∨ trailing.star = false
  ordinary_bound :
    ∀ {segment},
      ListInfix segment steps →
      segment ≠ [] →
      pc1OrdinaryInternal p segment ≤ p.C
  ordinary_terminal_bound :
    ∀ {suffix},
      ListSuffix suffix steps →
      suffix ≠ [] →
      pc1OrdinaryInternal p suffix -
          trailing.ordinaryCost p ≤
        terminalWeight p terminal1Inside terminal2Inside
          terminal3Inside
  open_terminal_bound :
    ∀ {before openFirst after},
      ListSuffix (before ++ openFirst :: after) steps →
      pc1OpenInternal p before openFirst after -
          trailing.openCost p ≤
        pc1ThreadBoundary p terminal1Inside terminal2Inside
          terminal3Inside
  violation :
    1 + terminalCount terminal1Inside terminal2Inside
        terminal3Inside ≤
      pc1RawIncrement steps - (trailing.raw : ℤ)

theorem PC1ScoreModel.execution_trace
    {p : Parameters} (model : PC1ScoreModel p)
    {pref : List PC1OrderedStep} {state : PC1State}
    (execution : PC1Execution p pref state)
    (hprefix : ListPrefix pref model.steps) :
    PC1NoncertifyingTrace p state := by
  induction execution with
  | initial => exact .initial
  | @snoc before prior execution step ih =>
      have hbefore : ListPrefix before model.steps := by
        obtain ⟨tail, hfull⟩ := hprefix
        refine ⟨step :: tail, ?_⟩
        simpa [List.append_assoc] using hfull
      have priorTrace := ih hbefore
      have hsplit : ∃ after,
          model.steps = before ++ step :: after := by
        obtain ⟨tail, hfull⟩ := hprefix
        exact ⟨tail, by simpa [List.append_assoc] using hfull⟩
      obtain ⟨after, hfull⟩ := hsplit
      have hunique : prior.starSeen = false ∨
          step.gap.star = false := by
        rw [execution.starSeen]
        exact model.unique_star hfull
      have hadmissible :
          1 ≤ step.gap.raw ∨
            prior.balance ≤ (step.gap.raw : ℤ) := by
        by_cases hempty : before = []
        · right
          subst before
          rw [execution.balance]
          simp [pc1RawIncrement]
        · left
          exact model.separated hfull hempty
      have hmeaning := (execution.snoc step).ordinaryMeaning
      have hnocert :
          (pc1Step p prior step.gap step.run).ordinary ≤ p.C := by
        rcases hmeaning with ⟨hempty, _⟩ |
            ⟨left, suffix, hprefSplit, hne, hscore⟩
        · simp at hempty
        · rw [hscore]
          apply model.ordinary_bound
          · obtain ⟨tail, hmodel⟩ := hprefix
            refine ⟨left, tail, ?_⟩
            rw [hmodel, hprefSplit, List.append_assoc]
          · exact hne
      exact priorTrace.step step.gap step.run step.run_positive
        hunique hadmissible hnocert

/-- Q1-23: the exact score-level PC1D ordered model is infeasible at
every word length and all eight terminal placements. -/
theorem PC1ScoreModel.infeasible
    {p : Parameters} (model : PC1ScoreModel p) : False := by
  obtain ⟨state, execution⟩ :=
    exists_pc1Execution p model.steps
  by_cases hempty : model.steps = []
  · have hviolation := model.violation
    rw [hempty] at hviolation
    simp [pc1RawIncrement] at hviolation
    have hcount :
        0 ≤ terminalCount model.terminal1Inside
          model.terminal2Inside model.terminal3Inside := by
      cases h1 : model.terminal1Inside <;>
        cases h2 : model.terminal2Inside <;>
        cases h3 : model.terminal3Inside <;>
        simp [terminalCount, h1, h2, h3]
    have hraw : (0 : ℤ) ≤ model.trailing.raw := by positivity
    omega
  · have trace :=
      model.execution_trace execution ⟨[], by simp⟩
    have hordMeaning := execution.ordinaryMeaning
    have hopenMeaning := execution.openMeaning
    have hordTerminal :
        state.ordinary - model.trailing.ordinaryCost p ≤
          terminalWeight p model.terminal1Inside
            model.terminal2Inside model.terminal3Inside := by
      rcases hordMeaning with ⟨hzero, _⟩ |
          ⟨before, suffix, hsplit, hne, hscore⟩
      · exact (hempty hzero).elim
      · rw [hscore]
        exact model.ordinary_terminal_bound
          ⟨before, hsplit⟩ hne
    have hopenTerminal :
        state.openThread - model.trailing.openCost p ≤
          pc1ThreadBoundary p model.terminal1Inside
            model.terminal2Inside model.terminal3Inside := by
      rcases hopenMeaning with ⟨hzero, _⟩ |
          ⟨outer, before, openFirst, after, hsplit, hscore⟩
      · exact (hempty hzero).elim
      · rw [hscore]
        apply model.open_terminal_bound
        exact ⟨outer, by
          simpa [List.append_assoc] using hsplit⟩
    have hbalance := execution.balance
    have hviolation :
        1 + terminalCount model.terminal1Inside
            model.terminal2Inside model.terminal3Inside ≤
          state.balance - (model.trailing.raw : ℤ) := by
      rw [hbalance]
      exact model.violation
    have htrailingUnique :
        state.starSeen = false ∨ model.trailing.star = false := by
      rw [execution.starSeen]
      exact model.trailing_unique
    exact pc1_terminal_placement_contradiction p
      model.terminal1Inside model.terminal2Inside
      model.terminal3Inside state trace model.trailing
      htrailingUnique hordTerminal hopenTerminal hviolation

end Msverify.K3.Q1
