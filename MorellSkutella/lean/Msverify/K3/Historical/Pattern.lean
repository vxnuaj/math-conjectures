/- H24–H26 and H28. A greedy walk can leave no carrier completion.
Budget conservation assumes a fixed carrier. The pattern dual has nine
rows (three pairs, three upper bounds and three negated lower bounds). -/
import Msverify.K3.Historical.Parallel
import Msverify.K3.Core.UnitsOfNFull

namespace Msverify.K3.Historical.Counterexamples.H28

theorem optimum :
    (∀ z, TrianglePolytope z → (∑ i, z i) ≤ 3/2) ∧
    ∃ z : Fin 3 → ℤ, ((∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      z 0 + z 1 ≤ 1 ∧ z 0 + z 2 ≤ 1 ∧ z 1 + z 2 ≤ 1) ∧ ∑ i, z i = 1 := by
  constructor
  · rintro z ⟨_,h₁,h₂,h₃⟩
    rw [Fin.sum_univ_three]
    linarith
  · exact ⟨![1,0,0],by decide⟩

/-- Equality multipliers for the free primal variables. The order of
the three pair prices is 01, 02, 12. -/
def Dual (p u l : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ 0 ≤ u i ∧ 0 ≤ l i) ∧
  p 0 + p 1 + u 0 - l 0 = 1 ∧
  p 0 + p 2 + u 1 - l 1 = 1 ∧
  p 1 + p 2 + u 2 - l 2 = 1

def cost (p u : Fin 3 → ℝ) : ℝ := (∑ i, p i) + ∑ i, u i

theorem dual_min :
    Dual half 0 0 ∧ cost half 0 = 3/2 ∧
    ∀ p u l, Dual p u l → 3/2 ≤ cost p u := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Dual,half]
  · norm_num [cost,half,Fin.sum_univ_three]
  · rintro p u l ⟨h,h₁,h₂,h₃⟩
    simp only [cost,Fin.sum_univ_three]
    linarith [h 0,h 1,h 2]

/-- An integral objective with a finite maximum and no integer dual optimum. -/
theorem no_integral_dual :
    ¬ ∃ p u l : Fin 3 → ℤ,
      Dual (fun i => p i) (fun i => u i) (fun i => l i) ∧
      ∀ p' u' l', Dual p' u' l' → cost (fun i => p i) (fun i => u i) ≤ cost p' u' := by
  rintro ⟨p,u,l,h,hm⟩
  have e := (dual_min.2.2 _ _ _ h).antisymm
    ((hm half 0 0 dual_min.1).trans_eq dual_min.2.1)
  have hz : (3:ℤ) = 2 * ((∑ i, p i) + ∑ i, u i) := by
    have he : (3:ℝ) = 2 * ((∑ i, (p i:ℝ)) + ∑ i, (u i:ℝ)) := by
      unfold cost at e
      linarith
    exact_mod_cast he
  omega

end Msverify.K3.Historical.Counterexamples.H28

namespace Msverify.K3.Historical.H25

/-- Budget conservation for a fixed carrier. A partial assignment dominated by n
can use at most the slack on a tight or slack boundary. -/
theorem charge {A : Type*} (B : Finset A) (lo n used : A → ℤ)
    (hl : ∀ a ∈ B, lo a ≤ n a) (hu : ∀ a ∈ B, used a ≤ n a) :
    ∑ a ∈ B, max (used a - lo a) 0 ≤ (∑ a ∈ B, n a) - ∑ a ∈ B, lo a := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a ha =>
    max_le (sub_le_sub_right (hu a ha) (lo a)) (sub_nonneg.mpr (hl a ha))

theorem fixed_carrier {A V : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {tail head : A → V} {I : K3Instance tail head}
    (n lo used : A → ℤ)
    (hd : ∀ v, div tail head n v = lowerSupply tail head I v)
    (hl : ∀ a, lo a ≤ n a) (hu : ∀ a, used a ≤ n a)
    (S : Finset V) (hc : SuccessorClosed tail head S) (hs : I.source ∉ S) :
    ∑ a ∈ inCut tail head S, max (used a - lo a) 0 ≤
      ((if I.terminal 0 ∈ S then I.q else 0) + (if I.terminal 1 ∈ S then 1 else 0)) -
        ∑ a ∈ inCut tail head S, lo a := by
  rw [← carrier_inCut_sum (I := I) n hd S hc hs]
  exact charge _ lo n used (fun a _ => hl a) (fun a _ => hu a)

end Msverify.K3.Historical.H25

namespace Msverify.K3.Historical.Parallel.Greedy
open Vertex Arc Rules

def d : Commodity3 → ℤ
  | ⟨0,_⟩ => 7
  | ⟨1,_⟩ => 5
  | ⟨2,_⟩ => 4

def I := graph 2 d (by decide) (by decide)

noncomputable def X : K3FractionalFlow tail head I :=
  split (fun j => if j = 0 then 3 else 2) 5 (by decide) (by decide) (by decide)

def Q (j : Fin 2) := path j 0
def R := path (n := 2) 0 1
def P := path (n := 2) 0 2

theorem preference :
    (∀ i, X.normalized i (lane 1) < X.normalized i (lane 0)) ∧
    X.commodity 2 (lane 1) < X.commodity 2 (lane 0) ∧
    I.d2 + I.d3 ≤ X.aggregate (lane 0) ∧ Safe X (Q 0) R P := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [I,X,d,split,input,graph,K3FractionalFlow.normalized]
  · norm_num [I,X,d,split,input,graph]
  · norm_num [I,X,d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
      K3Instance.d2,K3Instance.d3]
  · rintro (i|i) <;> fin_cases i <;>
      simp [I,X,d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
        Q,R,P,path,DirectedPath.flow,arcListFlow,threePathLoad,K3Instance.d1,
        K3Instance.d2,K3Instance.d3] <;> norm_num

theorem no_completion : ¬ ∃ n, Base X n (Q 0) R P := by
  rintro ⟨n,h⟩
  have he : X.discountedLower P (lane 1) = 1 := by
    simp [I,X,d,split,input,graph,K3FractionalFlow.discountedLower,P,path,DirectedPath.flow,
      arcListFlow,K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
      K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
      K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
      K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3]
    norm_num
  have hi := h.2.2 (lane 1)
  rw [he] at hi
  have hq := h.2.1 (lane 0)
  erw [show (Q 0).flow (lane 0) + R.flow (lane 0) = 2 by decide] at hq
  have hs := h.1.2 s
  have ho : (Finset.univ.filter fun a : Arc 2 => tail a = s) = {lane 0,lane 1} := by decide
  have hn : (Finset.univ.filter fun a : Arc 2 => head a = s) = ∅ := by decide
  have hb : lowerSupply tail head I s = 2 := by
    have hm : I.q = 1 := by
      norm_num [I,d,graph,K3Instance.q,K3Instance.e2,K3Instance.m,K3Instance.d1,
        K3Instance.d2,K3Instance.d3]
    unfold lowerSupply
    rw [hm]
    decide
  rw [hb,div,ho,hn,Finset.sum_empty,sub_zero,Finset.sum_pair (by decide)] at hs
  omega

def carrier : Arc 2 → ℤ
  | lane _ => 1
  | last i => if i = 2 then 0 else 1

theorem alternative : Plain X carrier (Q 1) R P := by
  refine ⟨⟨⟨by decide,?_⟩,by decide,?_⟩,?_,?_⟩
  · have hm : I.q = 1 := by
      norm_num [I,d,graph,K3Instance.q,K3Instance.e2,K3Instance.m,K3Instance.d1,
        K3Instance.d2,K3Instance.d3]
    unfold lowerSupply
    rw [hm]
    decide
  · rintro (i|i) <;> fin_cases i <;>
      simp [I,X,d,split,input,graph,K3FractionalFlow.discountedLower,P,path,DirectedPath.flow,
        arcListFlow,K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
        K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
        K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
        K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3,carrier] <;> norm_num
  · exact fun z _ => (show ∀ a, (Q 1).flow a + R.flow a ≤ 1 by decide) z
  · rintro (i|i) <;> fin_cases i <;>
      simp [I,X,d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
        Q,R,P,path,DirectedPath.flow,arcListFlow,threePathLoad,K3Instance.d1,
        K3Instance.d2,K3Instance.d3] <;> norm_num

end Msverify.K3.Historical.Parallel.Greedy

/- Independent graph controls for H28. The native comparison is about
one objective. The feasibility gap has strictly enlarged thresholds. -/
namespace Msverify.K3.Historical.Parallel.Gaps
open Vertex Arc Rules

def I (n : ℕ) := graph n Greedy.d (by decide) (by decide)

theorem regime (n : ℕ) : (I n).OpenRegime ∧ (I n).q = 1 ∧ (I n).m = 1 ∧
    Function.Injective (I n).terminal := by
  refine ⟨?_,?_,?_,fun i j e => by exact dst.inj e⟩
  all_goals norm_num [I,graph,Greedy.d,K3Instance.OpenRegime,K3Instance.rho2,K3Instance.m,
    K3Instance.q,K3Instance.e2,K3Instance.d1,K3Instance.d2,K3Instance.d3]

variable {n : ℕ}

abbrev Input (n : ℕ) := K3FractionalFlow tail head (I n)

/-- Extra constraints in t3gap.py. These augment the native solution
structures, which already include the balances, nonnegativity, lower,
domination, full-value and unstrengthened pattern rows. -/
def Extra (X : Input n) (μ : ℝ) (f A B C : Arc n → ℝ) : Prop := ∀ a,
    f a ≤ ((I n).q : ℝ) + 1 ∧ A a ≤ 1 ∧ B a ≤ 1 ∧ C a ≤ 1 ∧
    f a - B a ≤ ((I n).q : ℝ) ∧
    (X.aggregate a < (I n).d2 + μ * (I n).d1 → A a + B a ≤ 1) ∧
    (X.aggregate a < (I n).d3 + μ * (I n).d1 → A a + C a ≤ 1) ∧
    (X.aggregate a < (I n).d2 + (I n).d3 - (I n).d1 + μ * (I n).d1 → B a + C a ≤ 1) ∧
    (X.aggregate a < (I n).d2 + (I n).d3 + μ * (I n).d1 → A a + B a + C a ≤ 2)

def RealRows (X : Input n) (μ : ℝ) (z : T3FractionalSolution X) : Prop :=
  Extra X μ z.carrier z.first z.second z.third

def IntRows (X : Input n) (μ : ℝ) (z : T3IntegerSolution X) : Prop :=
  Extra X μ (fun a => z.carrier a) (fun a => z.first a) (fun a => z.second a) (fun a => z.third a)

def Fits (X Y : Input n) : Prop := ∀ a,
    X.roundedAggregate a + X.lowerWindow a - (I n).c ≤
      (I n).c * fractionalT3Carrier Y a + (I n).e3 * Y.normalized 2 a ∧
    Y.normalized 0 a + Y.normalized 1 a ≤ 1 ∧
    Y.normalized 0 a + Y.normalized 2 a ≤ 1 ∧
    Y.normalized 1 a + Y.normalized 2 a ≤ 1

noncomputable def point (X Y : Input n) (h : Fits X Y) : T3FractionalSolution X where
  carrier := fractionalT3Carrier Y
  first := Y.normalized 0
  second := Y.normalized 1
  third := Y.normalized 2
  carrier_nonneg := fractionalT3Carrier_nonneg Y
  carrier_div := fractionalT3Carrier_div Y
  first_unit := ⟨Y.normalized_nonneg 0,Y.div_normalized 0⟩
  second_unit := ⟨Y.normalized_nonneg 1,Y.div_normalized 1⟩
  third_unit := ⟨Y.normalized_nonneg 2,Y.div_normalized 2⟩
  lower_row := fun a => (h a).1
  domination_row := fun a => by simp [fractionalT3Carrier,(regime n).2.1]
  full_value_row := fun a => by
    simp [fractionalT3Carrier,(regime n).2.1]
  first_second_row := fun a _ => (h a).2.1
  first_third_row := fun a _ => (h a).2.2.1
  second_third_row := fun a _ => (h a).2.2.2
  triple_row := fun a _ => by linarith [(h a).2.1,(h a).2.2.1,(h a).2.2.2]

theorem point_rows (X Y : Input n) (h : Fits X Y) (μ : ℝ) :
    RealRows X μ (point X Y h) := by
  intro a
  have hp := fun i => Y.normalized_le_one (Y.pathDecomposition tail head) i a
  obtain ⟨_,hr,hs,ht⟩ := h a
  simp only [point, fractionalT3Carrier, (regime n).2.1,Int.cast_one,one_mul]
  refine ⟨by linarith,hp 0,hp 1,hp 2,by linarith [hp 0],fun _ => hr,
    fun _ => hs,fun _ => ht,fun _ => by linarith⟩

noncomputable def integral (X : Input n) (u : Arc n → ℤ)
    (Q : DirectedPath tail head (I n).source ((I n).terminal 0))
    (R : DirectedPath tail head (I n).source ((I n).terminal 1))
    (P : DirectedPath tail head (I n).source ((I n).terminal 2))
    (h : Plain X u Q R P) : T3IntegerSolution X where
  carrier := u
  first := Q.flow
  second := R.flow
  third := P.flow
  carrier_nonneg := h.1.1.1
  carrier_div := h.1.1.2
  first_nonneg := Q.flow_nonneg
  first_div := Q.div_flow tail head
  second_nonneg := R.flow_nonneg
  second_div := R.div_flow tail head
  third_nonneg := P.flow_nonneg
  third_div := P.div_flow tail head
  lower_row := fun a => ((lower_iff X u P a).mp (h.1.2.2 a)).2
  domination_row := h.1.2.1
  full_value_row := fun a => by linarith [(forced X u Q R P h.1 a).1]
  first_second_row := fun a => (((plain_iff _ _ _ _ _).mp h).2.1 a).2.2.1
  first_third_row := fun a => (((plain_iff _ _ _ _ _).mp h).2.1 a).2.2.2.1
  second_third_row := fun a => (((plain_iff _ _ _ _ _).mp h).2.1 a).2.2.2.2.1
  triple_row := fun a => (((plain_iff _ _ _ _ _).mp h).2.1 a).2.2.2.2.2

theorem native_extra {X : Input n} (z : T3IntegerSolution X) : IntRows X 0 z := by
  obtain ⟨Q,R,P,hQ,hR,hP,_⟩ := z.paths_and_thresholds
  intro a
  have hu := z.full_value_row a
  have ha : z.first a ≤ 1 := by rw [hQ]; exact Q.flow_le_one a
  have hb : z.second a ≤ 1 := by rw [hR]; exact R.flow_le_one a
  have hc : z.third a ≤ 1 := by rw [hP]; exact P.flow_le_one a
  simp only [zero_mul,add_zero]
  exact_mod_cast (show z.carrier a ≤ (I n).q + 1 ∧ z.first a ≤ 1 ∧
    z.second a ≤ 1 ∧ z.third a ≤ 1 ∧ z.carrier a - z.second a ≤ (I n).q ∧
    (X.aggregate a < (I n).d2 → z.first a + z.second a ≤ 1) ∧
    (X.aggregate a < (I n).d3 → z.first a + z.third a ≤ 1) ∧
    (X.aggregate a < (I n).d2 + (I n).d3 - (I n).d1 → z.second a + z.third a ≤ 1) ∧
    (X.aggregate a < (I n).d2 + (I n).d3 → z.first a + z.second a + z.third a ≤ 2)
    from ⟨by omega,ha,hb,hc,by omega,z.first_second_row a,z.first_third_row a,
      z.second_third_row a,z.triple_row a⟩)

end Msverify.K3.Historical.Parallel.Gaps

namespace Msverify.K3.Historical.Parallel.Gaps
open Vertex Arc Rules

namespace Native

noncomputable def X : Input 3 :=
  split (fun j => if j = 0 then 1 else if j = 1 then 7 else 8) 16
    (by decide) (by decide) (by decide)

noncomputable def Y : Input 3 :=
  split (fun j => if j = 0 then 2 else 1) 4 (by decide) (by decide) (by decide)

theorem fits : Fits X Y := by
  rintro (j|j) <;> fin_cases j <;>
    simp [X,Y,I,graph,Greedy.d,split,input,fractionalT3Carrier,K3FractionalFlow.lowerWindow,
      K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
      K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
      K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3] <;> norm_num

def count : Arc 3 → ℤ
  | lane j | last j => if j = 2 then 0 else 1

theorem good : Plain X count (path 0 0) (path 1 1) (path 2 2) := by
  refine ⟨⟨⟨by decide,?_⟩,by decide,?_⟩,?_,?_⟩
  · unfold lowerSupply
    rw [(regime 3).2.1]
    decide
  · rintro (j|j) <;> fin_cases j <;>
      simp [I,X,Greedy.d,split,input,graph,K3FractionalFlow.discountedLower,path,
        DirectedPath.flow,arcListFlow,K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
        K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
        K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
        K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3,count] <;> norm_num
  · exact fun z _ => (show ∀ a : Arc 3, (path 0 0).flow a + (path 1 1).flow a ≤ 1 by decide) z
  · rintro (j|j) <;> fin_cases j <;>
      simp [I,X,Greedy.d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
        path,DirectedPath.flow,arcListFlow,threePathLoad,K3Instance.d1,
        K3Instance.d2,K3Instance.d3] <;> norm_num

theorem active : X.aggregate (lane 0) < (I 3).d2 ∧ X.aggregate (lane 0) < (I 3).d3 ∧
    X.aggregate (lane 0) < (I 3).d2 + (I 3).d3 - (I 3).d1 := by
  norm_num [X,I,Greedy.d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
     K3Instance.d1,K3Instance.d2,K3Instance.d3]

/-- Both native systems have feasible witnesses. Only the maximum of the
specified objective differs. The endpoints meet even the extra bounds. -/
theorem objective_gap :
    (∀ z : T3FractionalSolution X, z.first (lane 0) + z.second (lane 0) + z.third (lane 0) ≤ 3/2) ∧
    (∃ z : T3FractionalSolution X, RealRows X 0 z ∧
      z.first (lane 0) + z.second (lane 0) + z.third (lane 0) = 3/2) ∧
    (∀ z : T3IntegerSolution X, z.first (lane 0) + z.second (lane 0) + z.third (lane 0) ≤ 1) ∧
    ∃ z : T3IntegerSolution X, IntRows X 0 z ∧
      z.first (lane 0) + z.second (lane 0) + z.third (lane 0) = 1 := by
  obtain ⟨a,b,c⟩ := active
  refine ⟨?_,⟨_,point_rows X Y fits 0,?_⟩,?_,⟨_,native_extra (integral _ _ _ _ _ good),?_⟩⟩
  · intro z
    linarith [z.first_second_row _ a,z.first_third_row _ b,z.second_third_row _ c]
  · norm_num [point,Y,I,graph,Greedy.d,split,input,K3FractionalFlow.normalized]
  · intro z
    have h₁ := z.first_second_row _ a
    have h₂ := z.first_third_row _ b
    have h₃ := z.second_third_row _ c
    omega
  · decide +kernel

end Native

namespace Tightened

noncomputable def X : Input 2 := split (fun _ => 1) 2 (by decide) (by decide) (by decide)

theorem fits : Fits X X := by
  rintro (j|j) <;> fin_cases j <;>
    simp [X,I,graph,Greedy.d,split,input,fractionalT3Carrier,K3FractionalFlow.lowerWindow,
      K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
      K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
      K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3] <;> norm_num

theorem good : Plain X Greedy.carrier (path 1 0) (path 0 1) (path 0 2) := by
  refine ⟨⟨Greedy.alternative.1.1,by decide,?_⟩,?_,?_⟩
  · rintro (j|j) <;> fin_cases j <;>
      simp [I,X,Greedy.d,split,input,graph,K3FractionalFlow.discountedLower,path,
        DirectedPath.flow,arcListFlow,K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
        K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.e1,
        K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.rho1,
        K3Instance.rho2,K3Instance.d1,K3Instance.d2,K3Instance.d3,Greedy.carrier] <;> norm_num
  · exact fun z _ => (show ∀ a : Arc 2, (path 1 0).flow a + (path 0 1).flow a ≤ 1 by decide) z
  · rintro (j|j) <;> fin_cases j <;>
      simp [I,X,Greedy.d,split,input,graph,K3FractionalFlow.aggregate,Fin.sum_univ_three,
        path,DirectedPath.flow,arcListFlow,threePathLoad,K3Instance.d1,
        K3Instance.d2,K3Instance.d3] <;> norm_num

theorem blocked (z : T3IntegerSolution X) (hz : IntRows X 2 z) (j : Fin 2) :
    z.first (lane j) + z.second (lane j) + z.third (lane j) ≤ 1 := by
  obtain ⟨_,_,_,_,_,a,b,c,_⟩ := hz (lane j)
  have h₁ := a (by norm_num [X,I,graph,Greedy.d,split,input,K3FractionalFlow.aggregate,
    Fin.sum_univ_three,K3Instance.d1,K3Instance.d2])
  have h₂ := b (by norm_num [X,I,graph,Greedy.d,split,input,K3FractionalFlow.aggregate,
    Fin.sum_univ_three,K3Instance.d1,K3Instance.d3])
  have h₃ := c (by norm_num [X,I,graph,Greedy.d,split,input,K3FractionalFlow.aggregate,
    Fin.sum_univ_three,K3Instance.d1,K3Instance.d2,K3Instance.d3])
  dsimp only at h₁ h₂ h₃
  norm_cast at h₁ h₂ h₃
  omega

theorem source_sum (f : Arc 2 → ℤ) (i : Commodity3)
    (h : ∀ v, div tail head f v = endpointBalance (I 2).source ((I 2).terminal i) 1 v) :
    f (lane 0) + f (lane 1) = 1 := by
  have ho : (Finset.univ.filter fun a : Arc 2 => tail a = s) = {lane 0,lane 1} := by decide
  have hn : (Finset.univ.filter fun a : Arc 2 => head a = s) = ∅ := by decide
  have e := h s
  rw [div,ho,hn,Finset.sum_empty,sub_zero,Finset.sum_pair (by decide)] at e
  exact e.trans (by fin_cases i <;> decide)

/-- A feasibility gap only after adding 2 d₁ to each trigger threshold. -/
theorem tightened_gap :
    (∃ z, RealRows X 2 z) ∧ (¬ ∃ z, IntRows X 2 z) ∧ (∃ z, IntRows X 0 z) := by
  refine ⟨⟨_,point_rows X X fits 2⟩,?_,⟨_,native_extra (integral _ _ _ _ _ good)⟩⟩
  rintro ⟨z,h⟩
  have h₁ := source_sum z.first 0 z.first_div
  have h₂ := source_sum z.second 1 z.second_div
  have h₃ := source_sum z.third 2 z.third_div
  have ha := blocked z h 0
  have hb := blocked z h 1
  omega

end Tightened
end Msverify.K3.Historical.Parallel.Gaps
