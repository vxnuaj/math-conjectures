/- K01 with support restricted to the first two commodities.
   See BlueSupport.md for the placement and the two controls. -/
import Msverify.Foundations.Definitions
import Msverify.Shared.DirectedCuts

namespace Msverify.K3.BlueSupport

inductive Vertex
  | s | a1 | b1 | a2 | b2 | a3 | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Arc
  | enter1 | leave1 | enter2 | leave2 | enter3 | last3 | direct
  | feed1 | feed2 | first1 | first2 | first3 | second1 | second2 | second3
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | enter1 | direct | feed1 | feed2 => s
  | leave1 | first1 | second1 => a1
  | leave2 | first2 | second2 => a2
  | last3 | first3 | second3 => a3
  | enter2 => b1
  | enter3 => b2

def head : Arc → Vertex
  | enter1 => a1
  | enter2 => a2
  | enter3 => a3
  | leave1 | feed1 => b1
  | leave2 | feed2 => b2
  | first1 | first2 | first3 => t1
  | second1 | second2 | second3 => t2
  | last3 | direct => t3

def rank : Vertex → ℕ
  | s => 0
  | a1 => 1
  | b1 => 2
  | a2 => 3
  | b2 => 4
  | a3 => 5
  | t1 | t2 | t3 => 6

private theorem third (x y z : ℤ) : (![x,y,z] : Commodity3 → ℤ) 2 = z := rfl
attribute [local simp] third

def d : Commodity3 → ℤ := ![15,15,6]
def dst : Commodity3 → Vertex := ![t1,t2,t3]

def K : K3Instance tail head where
  source := s
  terminal := dst
  demand i := d i
  dag := ⟨rank,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := by norm_num [d]
  demand_order₂₃ := by norm_num [d]

theorem distinct : Function.Injective K.terminal := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def row : Arc → Commodity3 → ℤ
  | enter1 | enter2 | enter3 => ![5,5,5]
  | leave1 | leave2 | last3 => ![0,0,5]
  | direct => ![0,0,1]
  | feed1 | feed2 => ![5,5,0]
  | first1 | first2 | first3 => ![5,0,0]
  | second1 | second2 | second3 => ![0,5,0]

def X : K3FractionalFlow tail head K where
  commodity i a := row a i
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ row e j by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (fun e => row e j) w =
        endpointBalance s (dst j) (d j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem regime : K.m = 2 ∧ K.q = 1 ∧ K.c = 12 ∧ K.OpenRegime := by
  norm_num [K,d,K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.e2,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.OpenRegime,K3Instance.rho2]

def short : DirectedPath tail head K.source (K.terminal 2) where
  arcs := [direct]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp
  vertex_nodup := by decide

def zigzag : DirectedPath tail head K.source (K.terminal 2) where
  arcs := [enter1,leave1,enter2,leave2,enter3,last3]
  arcs_ne_nil := by decide
  arc_nodup := by decide
  start_eq := rfl
  end_eq := rfl
  chain := by simp [tail,head]
  vertex_nodup := by decide

def Positive (P : DirectedPath tail head K.source (K.terminal 2)) : Prop :=
  ∀ a ∈ P.arcs, 0 < X.commodity 2 a

theorem positive : Positive short ∧ Positive zigzag := by
  norm_num [Positive,short,zigzag,X,row]

def lower : Arc → ℤ
  | enter1 | enter2 | enter3 => 1
  | _ => 0

theorem counts (e : Arc) :
    X.undiscountedLower e = lower e ∧
    X.discountedLower short e = lower e ∧
    X.discountedLower zigzag e = 0 := by
  cases e <;> simp +decide [K3FractionalFlow.undiscountedLower,K3FractionalFlow.discountedLower,
    K3FractionalFlow.discountedLoad,K3FractionalFlow.roundedAggregate,K3FractionalFlow.lowerWindow,
    K3FractionalFlow.normalized,K3Instance.c,K3Instance.e1,K3Instance.e2,K3Instance.e3,
    K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3,
    K3Instance.rho1,K3Instance.rho2,DirectedPath.flow,arcListFlow,short,zigzag,
    K,d,X,row,lower] <;> norm_num [max_def]

def Ordinary (l n : Arc → ℤ) : Prop :=
  (∀ a, 0 ≤ n a) ∧ (∀ a, l a ≤ n a) ∧
  ∀ v, div tail head n v = lowerSupply tail head K v

def OnBlue (n : Arc → ℤ) : Prop :=
  ∀ a, X.commodity 0 a + X.commodity 1 a = 0 → n a = 0

def S : Finset Vertex := {a1,a2,a3,t1,t2,t3}

theorem forced_exit {n : Arc → ℤ} (h : Ordinary lower n) :
    1 ≤ n leave1 + n leave2 := by
  have hi : inCut tail head S = {enter1,enter2,enter3,direct} := by decide +kernel
  have ho : outCut tail head S = {leave1,leave2} := by decide +kernel
  have hs : ∑ v ∈ S, lowerSupply tail head K v = -2 := by
    unfold lowerSupply
    rw [regime.2.1]
    decide +kernel
  have hc := crossing_identity tail head n S
  simp_rw [h.2.2] at hc
  rw [hs,hi,ho] at hc
  simp at hc
  have h1 : 1 ≤ n enter1 := h.2.1 enter1
  have h2 : 1 ≤ n enter2 := h.2.1 enter2
  have h3 : 1 ≤ n enter3 := h.2.1 enter3
  have h0 := h.1 direct
  omega

theorem blocked : ¬ ∃ n, Ordinary lower n ∧ OnBlue n := by
  rintro ⟨n,h,hb⟩
  have hf := forced_exit h
  rw [hb leave1 (by norm_num [X,row]), hb leave2 (by norm_num [X,row])] at hf
  omega

theorem hard : ¬ ∃ n, Ordinary X.undiscountedLower n ∧ OnBlue n := by
  rw [show X.undiscountedLower = lower from funext fun a => (counts a).1]
  exact blocked

theorem fixed : Positive short ∧ ¬ ∃ n, Ordinary (X.discountedLower short) n ∧ OnBlue n := by
  rw [show X.discountedLower short = lower from funext fun a => (counts a).2.1]
  exact ⟨positive.1,blocked⟩

def nHard : Arc → ℤ
  | enter1 | leave1 | enter2 | first2 | feed2 | enter3 | second3 => 1
  | _ => 0

def nBlue : Arc → ℤ
  | enter1 | first1 | feed1 | enter2 | second2 => 1
  | _ => 0

theorem unrestricted :
    Ordinary X.undiscountedLower nHard ∧ Ordinary (X.discountedLower short) nHard ∧
    (∀ a, nHard a ≤ 1) ∧ (∀ a, 0 < X.aggregate a) := by
  have h : Ordinary lower nHard := by
    unfold Ordinary lowerSupply
    rw [regime.2.1]
    decide +kernel
  rw [show X.undiscountedLower = lower from funext fun a => (counts a).1,
    show X.discountedLower short = lower from funext fun a => (counts a).2.1]
  refine ⟨h,h,by decide,?_⟩
  intro a
  cases a <;> norm_num [K3FractionalFlow.aggregate, Fin.sum_univ_three,X,row]

theorem alternative :
    Positive zigzag ∧ Ordinary (X.discountedLower zigzag) nBlue ∧ OnBlue nBlue ∧
    (∀ a, nBlue a ≤ 1) := by
  refine ⟨positive.2,⟨by decide,fun a => ?_,?_⟩,fun a => ?_,by decide⟩
  · rw [(counts a).2.2]
    exact (show ∀ e, 0 ≤ nBlue e by decide) a
  · unfold lowerSupply
    rw [regime.2.1]
    decide +kernel
  · cases a <;> norm_num [X,row,nBlue]

end Msverify.K3.BlueSupport
