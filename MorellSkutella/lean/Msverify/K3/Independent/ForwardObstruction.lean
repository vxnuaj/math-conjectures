/- Two intermediate-mass events can destroy every symmetric dense
   heavy-light relation compatible with the forward triple implication. -/
import Msverify.K3.Independent.ForwardGraph

namespace Msverify.K3.Forward.Obstruction

open Finset

abbrev Slot := Fin 7
noncomputable def p (i : Slot) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => 4
  | 2 => 10
  | 3 => 4
  | 4 => 4
  | 5 => 7
  | _ => 2
def label : Slot → Fin 3 := ![0,0,1,2,2,0,1]
noncomputable def demand : Fin 3 → ℝ := ![12,12,8]

def A : Finset Slot := {1,2,3,5}
def B : Finset Slot := {2,3,5}
def C : Finset Slot := {3,5}
def F : Finset Slot := {5}
def U : Finset Slot := {4,5,6}
def V : Finset Slot := {1,5,6}

/-- The newest event is first. -/
def word := [V,U,F,C,B,A]

theorem input :
    (∀ i, 0 < p i) ∧ (∀ j, 0 < demand j) ∧ Antitone demand ∧ demand 0 = demand 1 ∧
    (∀ j, (∑ i, if label i = j then p i else 0) = demand j) ∧
    (∑ i, p i) = 2*12+8 := by
  refine ⟨?_,?_,?_,rfl,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [p,Matrix.cons_val]
  · intro j
    fin_cases j <;> norm_num [demand,Matrix.cons_val]
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [demand,Matrix.cons_val] at *
    contradiction
  · intro j
    fin_cases j <;> simp +decide [Fin.sum_univ_succ,demand,label,p,Matrix.cons_val] <;> norm_num
  norm_num [Fin.sum_univ_succ,p,Matrix.cons_val]

theorem masses :
    (∑ i ∈ A, p i) = 25 ∧ (∑ i ∈ B, p i) = 21 ∧ (∑ i ∈ C, p i) = 11 ∧
    (∑ i ∈ F, p i) = 7 ∧ (∑ i ∈ U, p i) = 13 ∧ (∑ i ∈ V, p i) = 13 := by
  simp +decide [A,B,C,F,U,V,p,sum_insert]
  norm_num

variable {i j k : Slot}

/-- At the first two events a position at zero ties down the other tokens. -/
private theorem first (h : History p 12 8 [B,A] i j k) :
    (k = 0 → i ∈ A ∧ j ∈ A) ∧ (i = 0 → j ∈ B ∧ k ∈ A) := by
  obtain ⟨ha,hb,_⟩ := masses
  cases h with
  | step prior testB lB rB zB =>
    cases prior with
    | step _ testA lA rA zA =>
      rw [ha,load,abs_le] at testA
      rw [hb,load,abs_le] at testB
      simp only [Exchange,A,B,mem_insert,mem_singleton] at *
      grind (splits := 32) only

/-- After the two capacity tests, an occupied slot 5 can no longer be
the second heavy if the first heavy is at 3, or if the light is at 5. -/
private theorem before (h : History p 12 8 [F,C,B,A] i j k) :
    (k = 0 → i ∈ A ∧ j ∈ A ∧ (i = 3 → j ≠ 5)) ∧
    (i = 0 → j ∈ B ∧ k ∈ A ∧ (k = 5 → j ≠ 5)) := by
  obtain ⟨_,_,hc,hf,_⟩ := masses
  cases h with
  | step prior testF lF rF zF =>
    cases prior with
    | step past testC lC rC zC =>
      have old := first past
      rw [hc,load,abs_le] at testC
      rw [hf,load,abs_le] at testF
      simp only [Exchange,A,B,C,F,mem_insert,mem_singleton] at *
      grind (splits := 32) only

/-- Both final events must be occupied. With a token at zero this forces
one of the others to be at 5 immediately before U. -/
theorem excludes (h : History p 12 8 word i j k) :
    (k = 0 → i ≠ 0 ∧ i ≠ 3) ∧ (i = 0 → k ≠ 4) := by
  obtain ⟨_,_,_,_,hu,hv⟩ := masses
  cases h with
  | step prior testV lV rV zV =>
    cases prior with
    | step past testU lU rU zU =>
      have old := before past
      rw [hu,load,abs_le] at testU
      rw [hv,load,abs_le] at testV
      simp only [Exchange,A,B,U,V,mem_insert,mem_singleton] at *
      grind (splits := 32) only

/-- Every heavy-light link of a Good witness must extend to a triple.
The other heavy may use any slot. -/
theorem project {H L : Slot → Slot → Prop}
    (h : Good p 12 8 (History p 12 8 word) H L) (link : L i k) :
    ∃ j, History p 12 8 word i j k := by
  have full := input.2.2.2.2.2
  have left : Hit H {i} univ :=
    h.hh.hit (singleton_nonempty _) univ_nonempty (by norm_num [full])
  have right : Hit L univ {k} :=
    h.hl.hit univ_nonempty (singleton_nonempty _) (by norm_num [full])
  have mid : Hit L {i} {k} := ⟨i,mem_singleton_self _,k,mem_singleton_self _,link⟩
  obtain ⟨i',hi,j,_,k',hk,ok⟩ :=
    h.triple left mid right (by norm_num [full])
  rw [mem_singleton] at hi hk
  subst i' k'
  exact ⟨j,ok⟩

theorem fails : ¬ Ready p 12 8 (History p 12 8 word) := by
  rintro ⟨H,L,h⟩
  have mass : 8 < ∑ i ∈ ({0} ∪ {0,3,4} : Finset Slot), p i := by
    simp +decide [p,sum_insert]
    norm_num
  obtain ⟨i,hi,k,hk,hit⟩ := h.hl.hit (singleton_nonempty _) (by simp) mass
  rw [mem_singleton] at hi
  subst i
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · obtain ⟨j,hj⟩ := project h hit
    exact ((excludes hj).1 rfl).1 rfl
  · obtain ⟨j,hj⟩ := project h (h.hl.symm hit)
    exact ((excludes hj).1 rfl).2 rfl
  · obtain ⟨j,hj⟩ := project h hit
    exact (excludes hj).2 rfl rfl

/-- At least one of the two mass-13 events takes a ready history to one
which is not ready. -/
theorem loses :
    ∃ (past : List (Finset Slot)) (E : Finset Slot),
      (∑ i ∈ E, p i) = 13 ∧ Ready p 12 8 (History p 12 8 past) ∧
      ¬ Ready p 12 8 (History p 12 8 (E :: past)) := by
  obtain ⟨ha,hb,hc,hf,hu,hv⟩ := masses
  by_cases h : Ready p 12 8 (History p 12 8 [U,F,C,B,A])
  · exact ⟨_,V,hv,h,fails⟩
  refine ⟨[F,C,B,A],U,hu,?_,h⟩
  apply ready_history input.1 (by norm_num) (by norm_num) input.2.2.2.2.2
  intro E he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;> norm_num [ha,hb,hc,hf]

/-- The original selection succeeds with no exchanges. -/
theorem selected : label 5 = 0 ∧ label 2 = 1 ∧ label 4 = 2 ∧
    History p 12 8 word 5 2 4 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold word
  repeat' apply History.step _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · exact History.free _ _ _
  all_goals
    simp +decide [load,A,B,C,F,U,V,p,sum_insert]
    norm_num

end Msverify.K3.Forward.Obstruction
