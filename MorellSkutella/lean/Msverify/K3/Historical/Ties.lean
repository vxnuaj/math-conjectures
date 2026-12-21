/- Exact checks at the strict trap and a nearby plateau, with a successful
routing for both. Scores use scale 20² in the kernel. -/
import Msverify.K3.Historical.GraphCertificates
import Msverify.K3.Historical.LocalSearch

namespace Msverify.K3.Historical.GraphCertificates.H04

open Msverify.K3.Historical.Counterexamples.H04
open Vertex Arc
open Msverify.K3.Historical.H03

abbrev Pair := DirectedPath tail head s t1 × DirectedPath tail head s t2
abbrev Code := Path1 × Path2

def table (k : ℤ) : Arc → ℤ
  | a0 | a2 | a8 => 133-k
  | a1 | a4 => 147+k
  | a3 | a7 => 0
  | a5 => k
  | a6 => 147
  | a9 => 140
  | a10 => 7
  | a11 => 133

noncomputable def test (k : ℤ) (a : Arc) : ℝ := (table k a : ℝ) / 20

theorem old_test : test 25 = x := by
  funext a
  cases a <;> norm_num [test,table,x]

theorem plateau_flow : FractionalMultiflow tail head s terminal demand2 (test 21) := by
  have hd : ∀ v, div tail head (table 21) v = intMultiflowBalance s terminal
      (fun _ => 140) v := by decide
  constructor
  · intro a
    cases a <;> norm_num [test, table]
  · intro v
    have e : test 21 = fun a => 1 / 20 * (table 21 a : ℝ) := by
      funext a
      unfold test
      ring
    rw [e, div_const_mul, div_intCast, hd]
    unfold intMultiflowBalance multiflowBalance endpointBalance realEndpointBalance
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num [demand2]

def codeLoad (p : Code) (a : Arc) : ℤ :=
  (if a ∈ path1Arcs p.1 then 140 else 0) + (if a ∈ path2Arcs p.2 then 140 else 0)

def score (k : ℤ) (p : Code) : ℤ := ∑ a, (codeLoad p a - table k a)^2

def Represents (p : Pair) (c : Code) : Prop :=
  (∀ a, (a ∈ p.1.arcs ↔ a ∈ path1Arcs c.1)) ∧
  (∀ a, (a ∈ p.2.arcs ↔ a ∈ path2Arcs c.2))

theorem first_code (p : DirectedPath tail head s t1) :
    ∃ c, ∀ a, (a ∈ p.arcs ↔ a ∈ path1Arcs c) := by
  rcases path1_lists p with h|h|h|h|h|h <;> rw [h] <;> decide

theorem second_code (p : DirectedPath tail head s t2) :
    ∃ c, ∀ a, (a ∈ p.arcs ↔ a ∈ path2Arcs c) := by
  rcases path2_lists p with h|h|h <;> rw [h] <;> decide

def pairLoad (p : Pair) : Arc → ℝ := actualLoad p.1 p.2

theorem Represents.load {p : Pair} {c : Code} (h : Represents p c) (a : Arc) :
    pairLoad p a = (codeLoad c a : ℝ) / 20 := by
  simp only [pairLoad, actualLoad, DirectedPath.flow,
    arcListFlow_eq_indicator p.1.arc_nodup, arcListFlow_eq_indicator p.2.arc_nodup,
    h.1, h.2, codeLoad]
  split_ifs <;> norm_num

theorem Represents.potential {p : Pair} {c : Code} (h : Represents p c) (k : ℤ) :
    sqPotential pairLoad (test k) p = (score k c : ℝ) / 400 := by
  unfold sqPotential score
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [h.load, test]
  ring

private theorem compare_scores :
    ∀ c d : Code, score 25 c = score 25 d → ∀ a, codeLoad c a = codeLoad d a := by
  decide +kernel

theorem generic_actual : GenericPotential pairLoad x := by
  rw [← old_test]
  intro p q hpq he
  obtain ⟨i,hi⟩ := first_code p.1
  obtain ⟨j,hj⟩ := second_code p.2
  obtain ⟨k,hk⟩ := first_code q.1
  obtain ⟨l,hl⟩ := second_code q.2
  have hp : Represents p (i,j) := ⟨hi,hj⟩
  have hq : Represents q (k,l) := ⟨hk,hl⟩
  rw [hp.potential, hq.potential, div_left_inj' (by norm_num : (400:ℝ) ≠ 0)] at he
  have h : score 25 (i,j) = score 25 (k,l) := by exact_mod_cast he
  apply hpq
  funext a
  rw [hp.load,hq.load,compare_scores _ _ h a]

def basePair : Pair := (currentPath1, currentPath2)
def baseCode : Code := (current1, current2)

def tiePath : DirectedPath tail head s t1 where
  arcs := [a1,a4,a6,a10]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [tail,head]
  vertex_nodup := by decide

def goodPair : Pair :=
  (⟨[a0,a2,a8,a11], by decide, by decide, rfl, rfl, by simp [tail,head], by decide⟩,
   ⟨[a1,a4,a6,a9], by decide, by decide, rfl, rfl, by simp [tail,head], by decide⟩)

theorem good_control : FinalGoodAt goodPair.1 goodPair.2 ∧
    H03.FinalGoodAt pairLoad 7 (test 21) goodPair := by
  constructor <;> intro a <;> cases a <;>
    simp [pairLoad,actualLoad,goodPair,DirectedPath.flow,arcListFlow,test,table,x] <;> norm_num

theorem plateau :
    FractionalMultiflow tail head s terminal demand2 (test 21) ∧
    (∀ p : Pair, p.1 = currentPath1 ∨ p.2 = currentPath2 →
      sqPotential pairLoad (test 21) basePair ≤ sqPotential pairLoad (test 21) p) ∧
    pairLoad basePair ≠ pairLoad (tiePath,currentPath2) ∧
    sqPotential pairLoad (test 21) basePair = sqPotential pairLoad (test 21) (tiePath,currentPath2) ∧
    ¬ H03.FinalGoodAt pairLoad 7 (test 21) basePair := by
  have hb : Represents basePair baseCode := by unfold Represents; decide
  have ht : Represents (tiePath,currentPath2) (.BCEt1,current2) := by unfold Represents; decide
  refine ⟨plateau_flow,?_,?_,?_,?_⟩
  · have h₁ : ∀ i, score 21 baseCode ≤ score 21 (i,current2) := by decide
    have h₂ : ∀ j, score 21 baseCode ≤ score 21 (current1,j) := by decide
    rintro ⟨p,q⟩ (e|e)
    · change p = currentPath1 at e
      subst p
      obtain ⟨j,hj⟩ := second_code q
      have h : Represents (currentPath1,q) (current1,j) := ⟨hb.1,hj⟩
      rw [hb.potential, h.potential]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₂ j) (by norm_num)
    · change q = currentPath2 at e
      subst q
      obtain ⟨i,hi⟩ := first_code p
      have h : Represents (p,currentPath2) (i,current2) := ⟨hi,hb.2⟩
      rw [hb.potential, h.potential]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₁ i) (by norm_num)
  · intro he
    have h := congrFun he a6
    simp [pairLoad,basePair,actualLoad,currentPath1,currentPath2,
      tiePath,DirectedPath.flow,arcListFlow] at h
  · rw [hb.potential, ht.potential, show score 21 baseCode = score 21 (.BCEt1,current2) by decide]
  · intro h
    have h6 := h a6
    simp [pairLoad,basePair,actualLoad,currentPath1,currentPath2,
      DirectedPath.flow,arcListFlow,test,table] at h6
    norm_num at h6


abbrev Route := Routing tail head s terminal
def current : Route := Fin.cases currentPath1 (Fin.cases currentPath2 (fun j => Fin.elim0 j))
def actual (r : Route) := Msverify.routingLoad tail head demand2 r

theorem load_pair (r : Route) : actual r = pairLoad (r 0, r 1) := by
  funext a
  rw [actual,Msverify.routingLoad,Fin.sum_univ_two]
  rfl

/-- The exact antecedent obstructed by the example, including genericity
on the actual dependent product of all paths. -/
theorem strict_trap :
    IsRankedDAG tail head ∧ FractionalMultiflow tail head s terminal demand2 x ∧
    GenericPotential actual x ∧ StrictLocalMinimum actual Search.Neighbor x current ∧
    ¬ H03.FinalGoodAt actual 7 x current := by
  refine ⟨graph_is_acyclic,x_is_fractional_multiflow,?_,?_,?_⟩
  · intro p q h
    unfold sqPotential
    rw [load_pair,load_pair]
    rw [load_pair,load_pair] at h
    exact generic_actual _ _ h
  · rintro _ ⟨i,p,rfl⟩ hne
    unfold sqPotential
    rw [load_pair,load_pair]
    rw [load_pair,load_pair] at hne
    fin_cases i
    · simp only at hne ⊢
      exact every_actual_first_move_increases p (fun h => hne (by rw [h]; rfl))
    · simp only at hne ⊢
      exact every_actual_second_move_increases p (fun h => hne (by rw [h]; rfl))
  · intro h
    have hh := h a6
    rw [load_pair] at hh
    change |actualLoad currentPath1 currentPath2 a6 - x a6| ≤ 7 at hh
    simp [actualLoad,currentPath1,currentPath2,DirectedPath.flow,arcListFlow,x] at hh
    norm_num at hh

end Msverify.K3.Historical.GraphCertificates.H04
