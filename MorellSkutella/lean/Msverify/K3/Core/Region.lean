/- K07 and K19 on the boundary of the region unable to reach the third terminal. -/
import Msverify.Foundations.Certificates
import Msverify.K3.Core.BridgeSafety
import Msverify.K3.Core.SubtractionAndTightSafety
import Msverify.K3.Live.JointSelection
import Msverify.K3.Q1.GraphControl

namespace Msverify.K3.Region

section
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

noncomputable def U (I : K3Instance tail head) : Finset V :=
  unreachableRegion tail head (I.terminal 2)

theorem closed (I : K3Instance tail head) : SuccessorClosed tail head (U I) :=
  unreachableRegion_successorClosed tail head (I.terminal 2)

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem target_outside (I : K3Instance tail head) : I.terminal 2 ∉ U I := by
  classical
  intro h
  exact (Finset.mem_filter.mp h).2 Relation.ReflTransGen.refl

theorem source_outside (X : K3FractionalFlow tail head I) : I.source ∉ U I := by
  intro h
  exact target_outside I (terminal_mem_of_positive_decomposition (I.demand_pos 2)
    (X.pathDecomposition tail head 2) (closed I) h)

/-- The membership formula covers all four placements of the other two terminals. -/
theorem sole (X : K3FractionalFlow tail head I) (a : A)
    (he : inCut tail head (U I) = {a}) :
    X.aggregate a =
      (if I.terminal 0 ∈ U I then I.d1 else 0) +
      (if I.terminal 1 ∈ U I then I.d2 else 0) := by
  have ho : outCut tail head (U I)ᶜ = {a} := by
    rw [← he]
    ext e
    simp [outCut,inCut]
  have hi : inCut tail head (U I)ᶜ = ∅ := by
    rw [← show outCut tail head (U I) = ∅ from closed I]
    ext e
    simp [outCut,inCut]
  rw [uniqueExit_aggregate_eq X _ a ho (Finset.mem_compl.mpr (source_outside X)),hi]
  simp [outsideDemand,Fin.sum_univ_three,target_outside,K3Instance.d1,K3Instance.d2]

theorem both (X : K3FractionalFlow tail head I) (a : A)
    (he : inCut tail head (U I) = {a})
    (h1 : I.terminal 0 ∈ U I) (h2 : I.terminal 1 ∈ U I) :
    X.aggregate a = I.d1 + I.d2 := by
  rw [sole X a he, if_pos h1, if_pos h2]

/-- At q = 1 a positive lower count on a sole entry forces both placements. -/
theorem positive (X : K3FractionalFlow tail head I) (hq : I.q = 1) (a : A)
    (he : inCut tail head (U I) = {a}) (hp : 0 < X.undiscountedLower a) :
    I.terminal 0 ∈ U I ∧ I.terminal 1 ∈ U I ∧ X.aggregate a = I.d1 + I.d2 := by
  suffices h : I.terminal 0 ∈ U I ∧ I.terminal 1 ∈ U I from
    ⟨h.1,h.2,both X a he h.1 h.2⟩
  by_contra h
  have hx (i) : X.commodity i a = if I.terminal i ∈ U I then I.demand i else 0 := by
    have hc := X.commodity_crossing i (U I)
    rw [he,show outCut tail head (U I) = ∅ from closed I,if_neg (source_outside X)] at hc
    simpa using hc
  have hc : I.e1 = I.c := by simp [K3Instance.e1,K3Instance.c,hq]
  have hd : I.c + I.rho1 = I.d1 := by rw [K3Instance.rho1,hc]; ring
  apply (not_le_of_gt ((X.lower_positive_iff a).mp hp))
  rw [← sub_nonpos,JS.lower_iff,zero_add,hd]
  rw [sole X a he]
  simp only [K3FractionalFlow.roundedAggregate,K3FractionalFlow.normalized,hx,
    if_neg (target_outside I),hc,← show I.c = I.e2 from rfl]
  have h0 : 0 < I.c := I.e2_pos
  have h1 : 0 < I.d1 := I.demand_pos 0
  by_cases hi : I.terminal 0 ∈ U I <;> by_cases hj : I.terminal 1 ∈ U I <;>
    simp [hi,hj,(I.demand_pos 0).ne',(I.demand_pos 1).ne',h0.le,h1.le,I.d2_le_d1] at h ⊢

def Tight (X : K3FractionalFlow tail head I) : Prop :=
  I.m = 1 ∧
  ∑ e ∈ inCut tail head (U I), X.undiscountedLower e =
    -∑ v ∈ U I, absorbedSupply tail head I v

/-- Use the absorbed equality on this very boundary, with any number of entries. -/
theorem doubled (X : K3FractionalFlow tail head I) (n : A → ℤ)
    (hl : ∀ e, X.undiscountedLower e ≤ n e)
    (hd : ∀ v, div tail head n v = absorbedSupply tail head I v)
    (ht : Tight X) (a : A) (he : a ∈ inCut tail head (U I)) (hn : 2 ≤ n a) :
    n a = X.undiscountedLower a ∧ 2 * I.c < X.aggregate a ∧ I.d2 < X.aggregate a := by
  have h := units_of_n_tight tail head n X.undiscountedLower (absorbedSupply tail head I)
    (U I) hd (closed I) hl ht.2 a he
  rw [h] at hn
  have h2 : 2 * I.c < X.aggregate a := by
    simpa using subtraction_of_undiscountedLower X (X.pathDecomposition tail head) a 2
      (by decide) hn
  exact ⟨h,h2,subtraction_two_slots_d2 X a h2⟩

end

open Q1.GraphControl Q1.GraphControl.Arc in
/-- A feasible S2X carrier can double a mid entry with zero lower count. -/
theorem without_tightness :
    (K false).m = 1 ∧ (K false).q = 1 ∧ (K false).OpenRegime ∧
    a ∈ inCut tail (head false) (U (K false)) ∧
    (s2x false).carrier a = 2 ∧ (X false).undiscountedLower a = 0 ∧
    (X false).Mid a ∧ ¬ Tight (X false) := by
  have he : a ∈ inCut tail (head false) (U (K false)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,source_outside (X false),
      (reachability false).mpr rfl⟩
  obtain ⟨hm,hq,ho⟩ := regime false
  have hn : (s2x false).carrier a = 2 := rfl
  refine ⟨hm,hq,ho,he,hn,lowers false a,(eligible false).1,?_⟩
  intro ht
  have h := (doubled (X false) (s2x false).carrier (fun f => ((s2x false).bounds f).1)
    (s2x false).divergence ht a he hn.ge).1
  rw [lowers, hn] at h
  omega


namespace Example

inductive Vertex
  | s | t2 | t1 | t3
  deriving Fintype, DecidableEq

inductive Arc
  | one | two | three | spare
  deriving Fintype, DecidableEq

open Vertex Arc

/-- If shared, the first path reaches its terminal through the second.
Otherwise the first terminal has an unused outgoing arc to the third. -/
def tail (shared : Bool) : Arc → Vertex
  | one => if shared then t2 else s
  | spare => if shared then s else t1
  | two | three => s

def head : Arc → Vertex
  | one => t1
  | two => t2
  | three | spare => t3

def rank : Vertex → ℕ
  | s => 0
  | t2 => 1
  | t1 => 2
  | t3 => 3

def dst : Commodity3 → Vertex
  | ⟨0,_⟩ => t1
  | ⟨1,_⟩ => t2
  | ⟨2,_⟩ => t3

def d (shared : Bool) : Commodity3 → ℤ
  | ⟨0,_⟩ => if shared then 11 else 12
  | ⟨1,_⟩ => 11
  | ⟨2,_⟩ => 6

def K (shared : Bool) : K3Instance (tail shared) head where
  source := s
  terminal := dst
  demand i := d shared i
  dag := ⟨rank,by cases shared <;> decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ b j, 0 < d b j by decide) shared i
  demand_order₁₂ := by cases shared <;> norm_num [d]
  demand_order₂₃ := by norm_num [d]

theorem distinct (b : Bool) : Function.Injective (K b).terminal := by
  change Function.Injective dst
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def paths (shared : Bool) (i : Commodity3) : Arc → ℤ
  | one => if i.val = 0 then 1 else 0
  | two => if i.val = 1 ∨ (shared = true ∧ i.val = 0) then 1 else 0
  | three => if i.val = 2 then 1 else 0
  | spare => 0

def data (shared : Bool) (i : Commodity3) (a : Arc) : ℤ := d shared i * paths shared i a

def X (shared : Bool) : K3FractionalFlow (tail shared) head (K shared) where
  commodity i a := data shared i a
  nonneg i a := by exact_mod_cast (show ∀ b j e, 0 ≤ data b j e by decide) shared i a
  divergence i v := by
    have h : ∀ b j w, div (tail b) head (data b j) w =
        endpointBalance s (dst j) (d b j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem regime (b : Bool) :
    (K b).m = 1 ∧ (K b).q = (if b then 1 else 2) ∧ (K b).OpenRegime := by
  cases b <;> norm_num [K,d,K3Instance.m,K3Instance.q,K3Instance.e2,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.OpenRegime,K3Instance.rho2]

def zone (shared : Bool) : Finset Vertex := if shared then {t2,t1} else {t2}

theorem region (b : Bool) : U (K b) = zone b := by
  classical
  have hc : SuccessorClosed (tail b) head (zone b) := by
    cases b <;> unfold SuccessorClosed <;> decide
  have h3 : t3 ∉ zone b := by cases b <;> decide
  ext v
  rw [U,unreachableRegion,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  refine ⟨fun h => ?_,fun hv => not_reachable_of_successorClosed _ _ hc hv h3⟩
  cases v with
  | s => exact False.elim (h (Relation.ReflTransGen.single ⟨three,rfl,rfl⟩))
  | t2 => cases b <;> decide
  | t1 =>
    cases b
    · exact False.elim (h (Relation.ReflTransGen.single ⟨spare,rfl,rfl⟩))
    · decide
  | t3 => exact False.elim (h Relation.ReflTransGen.refl)

theorem entry (b : Bool) : inCut (tail b) head (U (K b)) = {two} := by
  rw [region]
  cases b <;> decide

def lo (shared : Bool) : Arc → ℤ
  | two => if shared then 2 else 1
  | one => if shared then 0 else 1
  | _ => 0

theorem count (b : Bool) (a : Arc) : (X b).undiscountedLower a = lo b a := by
  cases b <;> cases a <;>
    simp +decide [K3FractionalFlow.undiscountedLower,K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,K3Instance.c,K3Instance.e1,
      K3Instance.e2,K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3,
      K3Instance.rho1,K3Instance.rho2,K,d,X,data,paths,lo] <;> norm_num [max_def]

def carrier (shared : Bool) (a : Arc) : ℤ :=
  (if shared then 1 else 2) * paths shared 0 a + paths shared 1 a + paths shared 2 a

theorem feasible (b : Bool) :
    (∀ a, (X b).undiscountedLower a ≤ carrier b a) ∧
    (∀ v, div (tail b) head (carrier b) v = absorbedSupply (tail b) head (K b) v) := by
  simp_rw [count,absorbedSupply,(regime b).2.1]
  cases b <;> decide +kernel

def s2x (b : Bool) : Q1.S2XCappedCarrier (X b) where
  carrier := carrier b
  divergence := (feasible b).2
  bounds a := by
    refine ⟨(feasible b).1 a,?_⟩
    cases b <;> cases a <;>
      simp +decide [s2xUpper,K3FractionalFlow.Thin,K3FractionalFlow.aggregate,
        Fin.sum_univ_three,X,data,paths,d,K,K3Instance.c,K3Instance.e2,K3Instance.m,
        K3Instance.d3,K3Instance.d2,K3Instance.rho2,carrier] <;> norm_num
    simp

theorem tight (b : Bool) : Tight (X b) := by
  refine ⟨(regime b).1,?_⟩
  rw [entry,Finset.sum_singleton,count,region]
  simp_rw [absorbedSupply,(regime b).2.1]
  cases b <;> decide +kernel

/-- A tight, positive sole entry alone does not imply the claimed mass bound. -/
theorem counterexample :
    (K false).m = 1 ∧ (K false).q = 2 ∧ (K false).OpenRegime ∧
    Tight (X false) ∧ inCut (tail false) head (U (K false)) = {two} ∧
    (X false).undiscountedLower two = 1 ∧ (X false).aggregate two = 11 ∧
    (X false).aggregate two < (K false).d1 + (K false).d2 := by
  refine ⟨(regime false).1,(regime false).2.1,(regime false).2.2,tight false,entry false,
    count false two,?_⟩
  rw [sole (X false) two (entry false),region]
  norm_num [zone,K,dst,K3Instance.d1,K3Instance.d2,d,show t1 ≠ t2 by decide]

/-- Both repairs apply to the same nonempty example. -/
theorem control :
    Tight (X true) ∧ inCut (tail true) head (U (K true)) = {two} ∧
    (X true).aggregate two = (K true).d1 + (K true).d2 ∧
    (X true).undiscountedLower two = 2 ∧ carrier true two = 2 ∧
    2 * (K true).c < (X true).aggregate two ∧ (K true).d2 < (X true).aggregate two := by
  have h := positive (X true) (regime true).2.1 two (entry true)
    (by rw [count]; decide)
  have hd := doubled (X true) _ (feasible true).1 (feasible true).2 (tight true) two
    (by rw [entry]; simp) (by decide)
  exact ⟨tight true,entry true,h.2.2,count true two,rfl,hd.2⟩

end Example

namespace Vacant

def tail : Fin 6 → Fin 5 := ![0,0,0,1,2,0]
def head : Fin 6 → Fin 5 := ![1,2,3,3,3,4]
def dst : Commodity3 → Fin 5 := ![1,2,3]
def d : Commodity3 → ℤ := ![3,3,2]

def K : K3Instance tail head where
  source := 0
  terminal := dst
  demand i := d i
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := le_rfl
  demand_order₂₃ := by change ((2:ℤ) : ℝ) ≤ ((3:ℤ) : ℝ); norm_num

def data : Commodity3 → Fin 6 → ℤ := ![![3,0,0,0,0,0],![0,3,0,0,0,0],![0,0,2,0,0,0]]

def X : K3FractionalFlow tail head K where
  commodity i a := data i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ data j e by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (data j) w =
        endpointBalance 0 (dst j) (d j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem distinct : Function.Injective K.terminal := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem region : U K = {4} := by
  classical
  have hc : SuccessorClosed tail head {4} := by unfold SuccessorClosed; decide
  ext v
  rw [U,unreachableRegion,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  refine ⟨fun h => ?_,fun hv => not_reachable_of_successorClosed _ _ hc hv (by decide)⟩
  fin_cases v
  · exact False.elim (h (Relation.ReflTransGen.single ⟨2,rfl,rfl⟩))
  · exact False.elim (h (Relation.ReflTransGen.single ⟨3,rfl,rfl⟩))
  · exact False.elim (h (Relation.ReflTransGen.single ⟨4,rfl,rfl⟩))
  · exact False.elim (h Relation.ReflTransGen.refl)
  · decide

/-- At q=1 the zero-count branch really occurs, even with distinct terminals. -/
theorem counterexample :
    K.m = 1 ∧ K.q = 1 ∧ K.OpenRegime ∧ Tight X ∧
    inCut tail head (U K) = {5} ∧ X.undiscountedLower 5 = 0 ∧
    X.aggregate 5 = 0 ∧ X.aggregate 5 < K.d1 + K.d2 := by
  have hc : K.m = 1 ∧ K.q = 1 ∧ K.OpenRegime := by
    have h1 : K.d1 = 3 := by change ((3:ℤ) : ℝ) = 3; norm_num
    have h2 : K.d2 = 3 := h1
    have h3 : K.d3 = 2 := by change ((2:ℤ) : ℝ) = 2; norm_num
    norm_num [K3Instance.m,K3Instance.q,K3Instance.OpenRegime,K3Instance.rho2,
      K3Instance.e2,h1,h2,h3]
  have he : inCut tail head (U K) = {5} := by rw [region]; decide
  have hz : X.aggregate 5 = 0 := by
    rw [sole X 5 he,region,if_neg (by decide),if_neg (by decide),zero_add]
  have hl := X.lower_zero_of_le 5 (hz.le.trans K.e2_pos.le)
  refine ⟨hc.1,hc.2.1,hc.2.2,⟨hc.1,?_⟩,he,hl,hz,?_⟩
  · rw [he,Finset.sum_singleton,hl,region,Finset.sum_singleton,absorbedSupply,hc.2.1]
    decide
  · rw [hz]
    exact add_pos (K.demand_pos 0) (K.demand_pos 1)

end Vacant

end Msverify.K3.Region
