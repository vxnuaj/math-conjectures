/- Two counts for one augmentation. Only one admits the requested labels. -/
import Msverify.K3.Independent.BluePrefix

namespace Msverify.K3.BluePrefix.Control

open Omit

abbrev V := Fin 6
abbrev A := Fin 9

-- Vertices s,l,r,u,f,g in this order.
def tail : A → V := ![0,0,0,1,1,1,2,2,2]
def head : A → V := ![1,2,5,3,3,4,3,3,4]
def x : A → ℤ := ![10,10,7,4,5,1,4,5,1]
def F : A → ℤ := ![16,10,7,4,5,7,4,5,1]
def bad : A → ℤ := ![2,1,0,1,1,0,0,0,1]
def good : A → ℤ := ![2,1,0,1,0,1,1,0,0]
def y : A → ℤ := ![16,11,0,11,0,5,11,0,0]
noncomputable def X (e : A) : ℝ := x e

def p : DirectedPath tail head 0 3 :=
  ⟨[0,3],by decide,by decide,rfl,rfl,by decide,by decide⟩
def t : DirectedPath tail head 0 3 :=
  ⟨[1,6],by decide,by decide,rfl,rfl,by decide,by decide⟩
def q : DirectedPath tail head 0 4 :=
  ⟨[0,5],by decide,by decide,rfl,rfl,by decide,by decide⟩
def r : DirectedPath tail head 0 4 :=
  ⟨[1,8],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem dag : IsRankedDAG tail head := ⟨Fin.val, by decide⟩

theorem pos (e : A) : 0 < X e := by
  unfold X
  exact_mod_cast (show ∀ i, 0 < x i by decide) e

theorem balance (v : V) :
    div tail head X v = realEndpointBalance 0 3 18 v +
      realEndpointBalance 0 4 2 v + realEndpointBalance 0 5 7 v := by
  have h : ∀ i, div tail head x i =
      endpointBalance 0 3 18 i + endpointBalance 0 4 2 i +
      endpointBalance 0 5 7 i := by decide +kernel
  unfold X
  rw [div_intCast,h]
  simp [endpointBalance,realEndpointBalance]

theorem cuts (S : Finset V) :
    ∑ v ∈ S, div tail head X v =
      (if 0 ∈ S then 27 else 0) - (if 3 ∈ S then 18 else 0) -
      (if 4 ∈ S then 2 else 0) - (if 5 ∈ S then 7 else 0) := by
  simp only [balance,Finset.sum_add_distrib,sum_realEndpointBalance]
  split_ifs <;> norm_num

theorem parameters (a : ℝ) :
    Input tail head 0 3 4 X 11 5 a ↔ 2 < a ∧ a ≤ 6 := by
  constructor
  · intro h
    obtain ⟨m,_,_,_,hs,he⟩ := h.cut {5}
    specialize hs (by decide) (by decide)
    rw [cuts] at he
    simp +decide at he
    constructor <;> linarith [h.au]
  rintro ⟨ha,hb⟩
  refine ⟨fun e => (pos e).le,by norm_num,by linarith,by linarith,fun S => ?_⟩
  refine ⟨(if 3 ∈ S then 2 else 0) + (if 4 ∈ S then 2 else 0) +
    (if 5 ∈ S then 7 else 0),?_,?_,?_,?_,?_⟩
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · intro h4
    rw [if_neg h4]
    split_ifs <;> norm_num
  · intro h3 h4
    rw [if_neg h3,if_neg h4]
    split <;> linarith
  rw [cuts]
  split_ifs <;> norm_num

theorem covered : Covers X (11+5) q := by
  refine ⟨fun e _ => pos e,fun _ _ e _ hh => ?_⟩
  have hx : X e ≤ 10 := by
    unfold X
    exact_mod_cast (show ∀ i, x i ≤ 10 by decide) e
  linarith

theorem protects : Protects X 11 5 6 q := by
  intro P hP e he hx
  rw [covered.2 P hP e he hx.le,Int.cast_one]
  linarith

theorem augmented (e : A) : X e + 6*(q.flow e : ℝ) = (F e : ℝ) := by
  unfold X
  exact_mod_cast (show ∀ i, x i + 6*q.flow i = F i by decide +kernel) e

theorem counts (n : A → ℤ) (h : n = bad ∨ n = good) : Count X 11 6 3 q n := by
  refine ⟨fun e => ?_,?_⟩
  · rw [augmented]
    have chk : ∀ i, 0 ≤ n i ∧ (n i-1)*11 < F i ∧ F i < (n i+1)*11 := by
      rcases h with rfl|rfl <;> decide +kernel
    exact_mod_cast chk e
  rcases h with rfl|rfl <;> decide +kernel

theorem trapped : Trap tail head 0 3 4 X 11 bad := by
  refine ⟨{1,3},0,by decide,by decide,by decide,?_,by decide +kernel,by decide,?_⟩
  · rw [show outCut tail head ({1,3} : Finset V) = {5} by decide +kernel]
    simp [bad]
  unfold X
  exact_mod_cast (show x 0 < 11 by decide)

theorem accepted : Realizes tail head 0 3 4 X 11 5 good := by
  refine ⟨p,t,q,fun e _ => pos e,fun e _ => pos e,fun e _ => pos e,fun e => ?_⟩
  refine ⟨(show ∀ i, good i = p.flow i + t.flow i + q.flow i by decide +kernel) e,?_⟩
  unfold X
  exact_mod_cast (show ∀ i, |11*p.flow i + 11*t.flow i + 5*q.flow i - x i| ≤ 11
    by decide +kernel) e

theorem weights :
    (∀ e, y e = 11*p.flow e + 11*t.flow e + 5*q.flow e) ∧
    (∀ e, |y e-x e| ≤ 7) ∧ |y 2-x 2| = 7 := by decide +kernel

/-- Every choice of path and admissible parameter violates the extra
mandatory-arc premise of Input.safe. -/
theorem avoidable (a : ℝ) (ha : Input tail head 0 3 4 X 11 5 a)
    (P : DirectedPath tail head 0 4) :
    ∃ (e : A) (R : DirectedPath tail head 0 4), P.flow e = 1 ∧ X e = 10 ∧
      11-a < X e ∧ X e < 11 ∧ Supported X R ∧ R.flow e = 0 := by
  have lo := ((parameters a).mp ha).1
  have eq := crossing_identity tail head P.flow {0,5}
  simp_rw [P.div_flow] at eq
  rw [sum_endpointBalance,
    show outCut tail head ({0,5} : Finset V) = {0,1} by decide +kernel,
    show inCut tail head ({0,5} : Finset V) = ∅ by decide +kernel] at eq
  simp +decide at eq
  rcases P.flow_eq_zero_or_one 0 with h|h
  · have hx : X 1 = 10 := by unfold X; exact_mod_cast (show x 1 = 10 by decide)
    exact ⟨1,q,by omega,hx,by linarith,by linarith,fun e _ => pos e,by decide +kernel⟩
  have hx : X 0 = 10 := by unfold X; exact_mod_cast (show x 0 = 10 by decide)
  exact ⟨0,r,h,hx,by linarith,by linarith,fun e _ => pos e,by decide +kernel⟩

/-- A single augmentation has both a trapped count and an admissible one. -/
theorem witness :
    IsRankedDAG tail head ∧ (∀ e, 0 < X e) ∧
    Input tail head 0 3 4 X 11 5 6 ∧ Covers X (11+5) q ∧ Protects X 11 5 6 q ∧
    Count X 11 6 3 q bad ∧ Count X 11 6 3 q good ∧
    Trap tail head 0 3 4 X 11 bad ∧ ¬Realizes tail head 0 3 4 X 11 5 bad ∧
    ¬Trap tail head 0 3 4 X 11 good ∧ Realizes tail head 0 3 4 X 11 5 good :=
  ⟨dag,pos,(parameters 6).mpr (by norm_num),covered,protects,
    counts _ (Or.inl rfl),counts _ (Or.inr rfl),trapped,
    fun h => h.no_trap trapped,accepted.no_trap,accepted⟩

end Msverify.K3.BluePrefix.Control
