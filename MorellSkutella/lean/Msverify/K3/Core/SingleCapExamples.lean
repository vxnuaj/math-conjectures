/- Scope checks for K03, K06 and K07a on two five-vertex DAGs. -/
import Msverify.K3.Core.Negative
import Msverify.K3.Core.BridgeSafety
import Msverify.K3.Historical.Parallel

namespace Msverify.K3.SingleCapExamples

/-- A supplied obstruction excludes every carrier, independently of compatibility. -/
theorem excludes {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {t h : A → V} {G : K3Instance t h} {X : K3FractionalFlow t h G}
    {P : DirectedPath t h G.source (G.terminal 2)} {a : A} {k : ℤ}
    (W : SingleCapWitness X P a k) : ¬ SingleCapFeasible X P a k := by
  rintro ⟨n,hl,hk,hd⟩
  have hc := crossing_identity t h n W.set
  simp only [hd,W.unique_exit,Finset.sum_singleton] at hc
  have hu : (∑ e ∈ inCut t h W.set, X.discountedLower P e) ≤
      ∑ e ∈ inCut t h W.set, n e := Finset.sum_le_sum fun e _ => hl e
  have hi := W.integer_violation
  omega

open Historical.Parallel Historical.Parallel.Vertex Historical.Parallel.Arc

/-- Two ordinary units travel via lane zero, one to each of the first two sinks. -/
def n : Arc 2 → ℤ
  | lane j => if j = 0 then 2 else 0
  | last i => if i = 2 then 0 else 1

namespace Lanes

def d : Commodity3 → ℤ
  | ⟨0,_⟩ => 6
  | ⟨1,_⟩ => 5
  | ⟨2,_⟩ => 2

def I := graph 2 d (by decide) (by decide)

noncomputable def X : K3FractionalFlow tail head I :=
  split (fun j => if j = 0 then 1 else 0) 1 (by decide) (by decide) (by decide)

def P := path (n := 2) 0 2

theorem parameters : I.m = 2 ∧ I.q = 1 ∧ I.c = 4 ∧ I.rho2 = 1 := by
  norm_num [I,graph,d,K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.rho2,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.e2]

theorem lower_rows : ∀ a, X.discountedLower P a = if a = lane 0 then 2 else 0 := by
  rintro (j|j) <;> fin_cases j <;>
    simp [X,I,graph,d,split,input,P,path,DirectedPath.flow,arcListFlow,
      K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,
      K3FractionalFlow.roundedAggregate,K3Instance.rho1,K3Instance.rho2,
      K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.d1,
      K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q] <;> norm_num

theorem controls :
    SingleCapFeasible X P (last 0) 1 ∧ SingleCapFeasible X P (lane 0) 2 ∧
    SingleCapFeasible X P (lane 1) 0 := by
  have hd : ∀ v, div tail head n v = lowerSupply tail head I v := by
    unfold lowerSupply
    rw [parameters.2.1]
    decide
  have hl : ∀ a, X.discountedLower P a ≤ n a := by
    simp only [lower_rows]
    decide
  exact ⟨⟨n,hl,by decide,hd⟩,⟨n,hl,by decide,hd⟩,⟨n,hl,by decide,hd⟩⟩

def S : Finset Vertex := {s,u,dst 1,dst 2}

theorem entries : inCut (tail (n := 2)) head S = ∅ := by decide

def witness : SingleCapWitness X P (last 0) 0 where
  set := S
  unique_exit := by decide
  integer_violation := by
    rw [entries,Finset.sum_empty]
    unfold lowerSupply
    rw [parameters.2.1]
    decide

/-- The compatible zero cap fails. Both the entry count and the bracket vanish. -/
theorem equality :
    X.discountedLower P (last 0) = 0 ∧ ¬ SingleCapFeasible X P (last 0) 0 ∧
    X.discountedLoad P (last 0) = I.c ∧
    X.normalized 1 (last 0) + (if I.terminal 1 ∈ S then 1 else 0) -
      (if I.source ∈ S then 1 else 0) = 0 := by
  refine ⟨by rw [lower_rows]; decide,excludes witness,?_⟩
  simp [X,I,graph,d,split,input,S,P,path,DirectedPath.flow,arcListFlow,
    K3FractionalFlow.discountedLoad,K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,
    K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.d1,
    K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]
  norm_num

/-- Equality in the original negative-entry formula, with no entries. -/
theorem tight :
    let E := inCut (tail (n := 2)) head witness.set
    ((0 + 1 : ℤ) : ℝ) * I.c - (Negative.count X P E : ℝ) * I.e3 -
      I.rho2 * (X.normalized 1 (last 0) + (if I.terminal 1 ∈ witness.set then 1 else 0) -
        if I.source ∈ witness.set then 1 else 0) = X.discountedLoad P (last 0) := by
  intro E
  have h : E = ∅ := entries
  rw [h,show witness.set = S from rfl,equality.2.2.1,equality.2.2.2]
  simp [Negative.count]

theorem no_singleton_exit (T : Finset Vertex) : outCut (tail (n := 2)) head T ≠ {lane 0} := by
  intro h
  have hz : lane 0 ∈ outCut (tail (n := 2)) head T := h.symm ▸ Finset.mem_singleton_self _
  have ho : lane 1 ∈ outCut (tail (n := 2)) head T := by
    simpa [outCut,tail,head] using hz
  rw [h] at ho
  exact (by decide : lane (1 : Fin 2) ∉ ({lane 0} : Finset (Arc 2))) ho

/-- Dropping compatibility breaks witness extraction even with an uncapped carrier. -/
theorem incompatible :
    X.discountedLower P (lane 0) = 2 ∧ ¬ SingleCapFeasible X P (lane 0) 0 ∧
    ¬ Nonempty (SingleCapWitness X P (lane 0) 0) := by
  have hl : X.discountedLower P (lane 0) = 2 := by rw [lower_rows]; decide
  refine ⟨hl,?_,fun ⟨W⟩ => no_singleton_exit W.set W.unique_exit⟩
  rintro ⟨f,h,hc,_⟩
  have := h (lane 0)
  omega

/-- At zero upper count the untruncated floor can be exactly zero. -/
theorem zero_upper :
    X.discountedUpper P (lane 1) = 0 ∧ X.discountedLoad P (lane 1) = 0 ∧
    X.upperWindow (lane 1) = I.rho2 ∧ X.discountedLoad P (lane 1) < X.upperWindow (lane 1) ∧
    ¬ X.discountedLoad P (lane 1) < X.upperWindow (lane 1) - I.c := by
  simp [X,I,graph,d,split,input,P,path,DirectedPath.flow,arcListFlow,
    K3FractionalFlow.discountedUpper,K3FractionalFlow.discountedLoad,
    K3FractionalFlow.upperWindow,K3FractionalFlow.normalized,
    K3FractionalFlow.roundedAggregate,K3Instance.rho1,K3Instance.rho2,
    K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.d1,
    K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]
  norm_num

end Lanes

namespace Shortcut

/-- Retarget lane one to the third sink. Lane zero still leads to the hub. -/
def target : Arc 2 → Vertex
  | lane j => if j = 0 then u else dst 2
  | last i => dst i

def d : Commodity3 → ℤ
  | ⟨0,_⟩ => 10
  | ⟨1,_⟩ => 9
  | ⟨2,_⟩ => 2

def I : K3Instance tail target where
  source := s
  terminal := dst
  demand := fun i => d i
  dag := ⟨(fun v => match v with | s => 0 | u => 1 | dst _ => 2),by decide⟩
  terminal_ne_source := by decide
  demand_pos := fun i => by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := by exact_mod_cast (show d 1 ≤ d 0 by decide)
  demand_order₂₃ := by exact_mod_cast (show d 2 ≤ d 1 by decide)

def x (i : Commodity3) : Arc 2 → ℤ
  | lane j => if (i = 2) ↔ (j = 1) then d i else 0
  | last k => if i = k ∧ i ≠ 2 then d i else 0

def X : K3FractionalFlow tail target I where
  commodity := fun i a => x i a
  nonneg := fun i a => by exact_mod_cast (show ∀ j e, 0 ≤ x j e by decide) i a
  divergence := by
    have hd : ∀ i v, div tail target (x i) v = endpointBalance s (dst i) (d i) v := by decide
    intro i v
    rw [div_intCast,hd]
    simp [endpointBalance,realEndpointBalance,I]

def route : Routing tail target I.source I.terminal := fun i =>
  { arcs := [lane 0,last i]
    arcs_ne_nil := by simp
    arc_nodup := by simp
    start_eq := rfl
    end_eq := rfl
    chain := by simp [tail,target]
    vertex_nodup := by simp [target,I] }

def P := route 2

theorem parameters : I.m = 4 ∧ I.q = 1 ∧ I.c = 8 ∧ I.rho2 = 1 ∧ I.e3 = 2 := by
  norm_num [I,d,K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.rho2,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.e2,K3Instance.e3]

theorem lower_rows : ∀ a, X.discountedLower P a = if a = lane 0 then 1 else 0 := by
  rintro (j|j) <;> fin_cases j <;>
    simp [X,I,d,x,P,route,DirectedPath.flow,arcListFlow,
      K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,
      K3FractionalFlow.roundedAggregate,K3Instance.rho1,K3Instance.rho2,
      K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.d1,
      K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q] <;> norm_num

theorem control : SingleCapFeasible X P (lane 0) 2 := by
  refine ⟨n,?_,by decide,?_⟩
  · simp only [lower_rows]
    decide
  · unfold lowerSupply
    rw [parameters.2.1]
    decide

def S : Finset Vertex := {s,dst 2}

theorem entries : inCut tail target S = {last 2} := by decide

def witness : SingleCapWitness X P (lane 0) I.q where
  set := S
  unique_exit := by decide
  integer_violation := by
    rw [entries,Finset.sum_singleton,lower_rows]
    unfold lowerSupply
    rw [parameters.2.1]
    decide

/-- The unique entry has negative discounted load and zero lower count. -/
theorem negative_entry :
    X.discountedLoad P (last 2) = -2 ∧ X.discountedLower P (last 2) = 0 ∧
    X.discountedLoad P (lane 0) = 14 ∧ X.normalized 1 (lane 0) = 1 := by
  rw [lower_rows]
  simp [X,I,d,x,P,route,DirectedPath.flow,arcListFlow,
    K3FractionalFlow.discountedLoad,K3FractionalFlow.normalized,
    K3FractionalFlow.roundedAggregate,K3Instance.e1,K3Instance.e2,K3Instance.e3,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]
  norm_num

/-- Equality with a nonempty entry set. A smaller penalty would fail here. -/
theorem tight :
    let E := inCut tail target witness.set
    Negative.count X P E = 1 ∧
    ((I.q + 1 : ℤ) : ℝ) * I.c - (Negative.count X P E : ℝ) * I.e3 -
      I.rho2 * (X.normalized 1 (lane 0) + (if I.terminal 1 ∈ witness.set then 1 else 0) -
        if I.source ∈ witness.set then 1 else 0) = X.discountedLoad P (lane 0) := by
  intro E
  have h : E = {last 2} := entries
  have hn : Negative.count X P E = 1 := by
    rw [h,Negative.count]
    norm_num [Finset.filter_singleton,negative_entry.1]
  obtain ⟨_,hq,hc,hr,he⟩ := parameters
  refine ⟨hn,?_⟩
  rw [hn,hc,hr,he,negative_entry.2.2.1,negative_entry.2.2.2,
    if_neg (show I.terminal 1 ∉ witness.set by decide),if_pos (show I.source ∈ witness.set by decide),hq]
  norm_num

/-- Even with compatibility and the numerical gap, deleting the upper-count
hypothesis invalidates the large-m cap. -/
theorem large_m_without_upper :
    4 ≤ I.m ∧ X.discountedLower P (lane 0) = I.q ∧
    I.e3 * ((P.flow (lane 0) : ℝ) + 1) + 2 * I.rho2 ≤ I.c ∧
    X.discountedUpper P (lane 0) = 2 ∧ ¬ SingleCapFeasible X P (lane 0) I.q := by
  obtain ⟨hm,hq,hc,hr,he⟩ := parameters
  refine ⟨hm.ge,by rw [lower_rows,hq]; decide,?_,?_,excludes witness⟩
  · rw [he,hc,hr,show P.flow (lane 0) = 1 by decide]
    norm_num
  · rw [K3FractionalFlow.discountedUpper,negative_entry.2.2.1,hc]
    simp [X,I,d,x,K3FractionalFlow.upperWindow,K3FractionalFlow.normalized,
      K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]
    norm_num

def direct : Routing tail target I.source I.terminal
  | ⟨0,_⟩ => route 0
  | ⟨1,_⟩ => route 1
  | ⟨2,_⟩ =>
    { arcs := [lane 1]
      arcs_ne_nil := by simp
      arc_nodup := by simp
      start_eq := rfl
      end_eq := rfl
      chain := by simp
      vertex_nodup := by decide }

/-- Sending the third path directly to its inside sink removes the excursion. -/
theorem direct_control :
    NoExitExcursion (I := I) direct S (lane 0) ∧
    routingLoad tail target I.demand direct (lane 0) = X.aggregate (lane 0) := by
  refine ⟨by unfold NoExitExcursion; decide,?_⟩
  simp [K3FractionalFlow.aggregate,routingLoad,Fin.sum_univ_three,I,d,X,x,direct,route,
    DirectedPath.flow,arcListFlow]

/-- The selected third path leaves the cut and returns to its inside sink.
The comparison under test is with the fractional load itself. -/
theorem excursion :
    I.source ∈ S ∧ outCut tail target S = {lane 0} ∧
    ¬ NoExitExcursion (I := I) route S (lane 0) ∧
    X.aggregate (lane 0) = 19 ∧ routingLoad tail target I.demand route (lane 0) = 21 := by
  refine ⟨by decide,by decide,fun h => h 2 (by decide) (by decide),?_⟩
  simp [K3FractionalFlow.aggregate,routingLoad,Fin.sum_univ_three,I,d,X,x,route,
    DirectedPath.flow,arcListFlow]
  norm_num

end Shortcut
end Msverify.K3.SingleCapExamples
