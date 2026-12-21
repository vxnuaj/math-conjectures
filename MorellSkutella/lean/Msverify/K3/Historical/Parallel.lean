/- Precise replacements for ambiguous steering language and controls
on what survives if the two early grid rounds are removed. -/
import Msverify.K3.Historical.WindowRules
import Msverify.EstablishedBounds.TheoremFGraph

namespace Msverify.K3.Historical.Parallel

open EstablishedBounds.TheoremF Rules

inductive Vertex
  | s | u | dst (i : Commodity3)
  deriving DecidableEq, Fintype

inductive Arc (n : ℕ)
  | lane (j : Fin n) | last (i : Commodity3)
  deriving DecidableEq, Fintype

open Arc Vertex

variable {n : ℕ}

def tail : Arc n → Vertex
  | lane _ => s
  | last _ => u

def head : Arc n → Vertex
  | lane _ => u
  | last i => dst i

def path (j : Fin n) (i : Commodity3) : DirectedPath (tail (n := n)) head s (dst i) where
  arcs := [lane j,last i]
  arcs_ne_nil := by simp
  arc_nodup := by simp
  start_eq := rfl
  end_eq := rfl
  chain := by simp [tail,head]
  vertex_nodup := by simp [head]

def graph (n : ℕ) (d : Commodity3 → ℤ) (hp : ∀ i, 0 < d i)
    (ho : d 1 ≤ d 0 ∧ d 2 ≤ d 1) : K3Instance (tail (n := n)) head where
  source := s
  terminal := dst
  demand := fun i => d i
  dag := ⟨(fun v => match v with | s => 0 | u => 1 | dst _ => 2),
    fun a => by cases a <;> simp [tail, head]⟩
  terminal_ne_source := by intro i; simp
  demand_pos := fun i => by exact_mod_cast hp i
  demand_order₁₂ := by exact_mod_cast ho.1
  demand_order₂₃ := by exact_mod_cast ho.2

def input (d : Commodity3 → ℤ) (w : Fin n → ℤ) (den : ℤ) (i : Commodity3) : Arc n → ℤ
  | lane j => d i * w j
  | last k => if i = k then d i * den else 0

noncomputable def split {d : Commodity3 → ℤ} {hp ho}
    (w : Fin n → ℤ) (den : ℤ) (hden : 0 < den)
    (hn : ∀ i a, 0 ≤ input d w den i a)
    (hd : ∀ i v, div tail head (input d w den i) v = endpointBalance s (dst i) (d i * den) v) :
    K3FractionalFlow tail head (graph n d hp ho) where
  commodity := fun i a => (den : ℝ)⁻¹ * input d w den i a
  nonneg := fun i a => mul_nonneg (inv_nonneg.mpr (by exact_mod_cast hden.le))
    (by exact_mod_cast hn i a)
  divergence := by
    intro i v
    rw [div_const_mul,div_intCast,hd]
    simp only [graph,realEndpointBalance,endpointBalance]
    have h : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    split_ifs <;> push_cast <;> field_simp <;> ring

namespace Steering

def d : Commodity3 → ℤ
  | ⟨0,_⟩ | ⟨1,_⟩ => 3
  | ⟨2,_⟩ => 2
def I := graph 9 d (by decide) (by decide)
noncomputable def X : K3FractionalFlow tail head I :=
  split (fun _ => 1) 9 (by decide) (by decide) (by decide)

theorem values (j : Fin 9) :
    X.roundedAggregate (lane j) = 2/3 ∧ X.upperWindow (lane j) = 7/9 ∧
    I.e1 = 2 ∧ I.e2 = 2 ∧ I.e3 = 2 := by
  norm_num [X,I,graph,d,split,input,K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.upperWindow,K3FractionalFlow.normalized,
    K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,K3Instance.e3,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]

theorem source_lane (f : Arc 9 → ℤ) (h : 0 < div tail head f s) :
    ∃ j, 1 ≤ f (lane j) := by
  by_contra he
  push Not at he
  have hem : (Finset.univ.filter fun a : Arc 9 => head a = s) = ∅ := by decide
  unfold div at h
  rw [hem,Finset.sum_empty,sub_zero] at h
  apply (not_lt.mpr _ h)
  apply Finset.sum_nonpos
  rintro (j|i) ha
  · exact Int.le_of_lt_add_one (he j)
  · simp [tail] at ha

/-- H13 variant. Even forcing down only arcs with positive upper window fails. -/
theorem no_steering :
    ¬ ∃ z : Arc 9 → ℤ, (∀ v, div tail head z v =
        I.m * lowerSupply tail head I v + endpointBalance I.source (I.terminal 2) 1 v) ∧
      ∀ a, 0 < X.upperWindow a → (z a : ℝ) * I.e3 ≤ X.roundedAggregate a := by
  rintro ⟨z,h,hz⟩
  have hs := h s
  norm_num [I,graph,d,lowerSupply,endpointBalance,K3Instance.m,K3Instance.q,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.e2] at hs
  obtain ⟨j,hj⟩ := source_lane z (by rw [hs]; simp)
  obtain ⟨he,hw,_,_,ht⟩ := values j
  have hb := hz _ (hw.symm ▸ (by norm_num : (0:ℝ) < 7/9))
  rw [he,ht] at hb
  linarith [show (1:ℝ) ≤ z (lane j) by exact_mod_cast hj]

/-- H14 variant, already impossible on its upper side. -/
theorem no_margin :
    ¬ ∃ r : Routing (tail (n := 9)) head I.source I.terminal, ∀ a,
      I.e1 * ((r 0).flow a : ℝ) + I.e2 * ((r 1).flow a : ℝ) +
        I.e3 * ((r 2).flow a : ℝ) - X.roundedAggregate a ≤ I.e1 - X.upperWindow a := by
  rintro ⟨r,h⟩
  have hs := (r 0).div_flow tail head s
  obtain ⟨j,hj⟩ := source_lane (r 0).flow (by rw [hs]; decide)
  obtain ⟨he,hw,hu,hv,ht⟩ := values j
  have hb := h (lane j)
  rw [he,hw,hu,hv,ht] at hb
  have hn (i : Commodity3) : (0:ℝ) ≤ (r i).flow (lane j) :=
    by exact_mod_cast (r i).flow_nonneg _
  linarith [hn 1,hn 2,show (1:ℝ) ≤ (r 0).flow (lane j) by exact_mod_cast hj]

def route : Routing (tail (n := 9)) head I.source I.terminal :=
  fun i => path (n := 9) ⟨i.val, by omega⟩ i

theorem safe : FinalGood tail head X route := by
  intro a
  cases a with
  | lane j =>
    fin_cases j <;> simp [X,I,split,input,graph,d,K3FractionalFlow.aggregate,
      routingLoad,route,path,DirectedPath.flow,arcListFlow,K3Instance.d1,Fin.sum_univ_three]
      <;> norm_num
  | last i =>
    fin_cases i <;> simp [X,I,split,input,graph,d,K3FractionalFlow.aggregate,
      routingLoad,route,path,DirectedPath.flow,arcListFlow,K3Instance.d1]
      <;> norm_num

end Steering

namespace Sharing

def d : Commodity3 → ℤ
  | ⟨0,_⟩ => 8
  | ⟨1,_⟩ => 5
  | ⟨2,_⟩ => 4

def I := graph 3 d (by decide) (by decide)

noncomputable def X : K3FractionalFlow tail head I :=
  split (fun j => if j = 0 then 2 else 7) 16 (by decide) (by decide) (by decide)

def carrier : Arc 3 → ℤ
  | lane _ => 1
  | last ⟨0,_⟩ => 2
  | last ⟨1,_⟩ => 1
  | last ⟨2,_⟩ => 0

def Q (j : Fin 3) := path j 0
def R (j : Fin 3) := path j 1
def P := path (n := 3) 0 2

theorem balanced : Carrier (I := I) carrier := by
  have h : I.q = 2 := by
    norm_num [I,graph,d,K3Instance.q,K3Instance.e2,K3Instance.m,
      K3Instance.d1,K3Instance.d2,K3Instance.d3]
  refine ⟨by decide,?_⟩
  unfold lowerSupply
  rw [h]
  decide

theorem lower : ∀ a, X.discountedLower P a ≤ carrier a := by
  rintro (j|j) <;> fin_cases j <;>
    simp [X,I,graph,d,split,input,carrier,P,path,DirectedPath.flow,arcListFlow,
      K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,
      K3FractionalFlow.roundedAggregate,K3Instance.rho1,K3Instance.rho2,
      K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,K3Instance.d1,
      K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q] <;> norm_num

theorem capped : ∀ a, upper X P a < carrier a → carrier a ≤ 1 := by
  rintro (j|j)
  · exact fun _ => le_rfl
  fin_cases j
  · simp [X,I,graph,d,split,input,carrier,P,path,DirectedPath.flow,arcListFlow,upper,
      K3FractionalFlow.discountedLoad,K3FractionalFlow.upperWindow,
      K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,K3Instance.rho1,
      K3Instance.rho2,K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.c,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q]
    norm_num
  all_goals exact fun _ => by decide

theorem thin : X.aggregate (lane 0) = 17/8 ∧ X.aggregate (lane 0) < I.d3 := by
  norm_num [X,I,graph,d,split,input,K3FractionalFlow.aggregate,Fin.sum_univ_three,
    K3Instance.d3]

/-- H17 variant. Hard lower rows, nonpairing on upper violations and even
the cap at one unit need not protect a Q,P pair. -/
theorem nonpairing_insufficient :
    Base X carrier (Q 0) (R 1) P ∧
    (∀ a, upper X P a < carrier a → (Q 0).flow a + (R 1).flow a ≤ 1 ∧ carrier a ≤ 1) ∧
    ¬ Safe X (Q 0) (R 1) P := by
  refine ⟨⟨balanced,by decide,lower⟩,fun a h =>
    ⟨(show ∀ z, (Q 0).flow z + (R 1).flow z ≤ 1 by decide) a,capped a h⟩,?_⟩
  intro h
  have e := h (lane 0)
  rw [thin.1] at e
  simp [threePathLoad,I,graph,d,K3Instance.d1,K3Instance.d2,K3Instance.d3,
    Q,R,P,path,DirectedPath.flow,arcListFlow] at e
  norm_num at e

/-- H29. A raw selection can use an R,P pair forbidden by the
class-capacity row on a thin arc. Both labels are essential. -/
theorem thin_pair :
    Restricted X carrier (Q 1) (R 0) P ∧
    (∀ a, JS.Rows X carrier (Q 1) (R 0) P a) ∧
    X.aggregate (lane 0) < I.d3 ∧
    1 < (Q 1).flow (lane 0) + (R 0).flow (lane 0) + P.flow (lane 0) := by
  have h : Plain X carrier (Q 1) (R 0) P := by
    refine ⟨⟨balanced,by decide,lower⟩,fun a _ =>
      (show ∀ z, (Q 1).flow z + (R 0).flow z ≤ 1 by decide) a,?_⟩
    rintro (j|j) <;> fin_cases j <;>
      simp [threePathLoad,X,I,graph,d,split,input,K3FractionalFlow.aggregate,
        K3Instance.d1,K3Instance.d2,K3Instance.d3,Q,R,P,path,
        DirectedPath.flow,arcListFlow,Fin.sum_univ_three] <;> norm_num
  exact ⟨⟨h,capped⟩,((plain_iff _ _ _ _ _).mp h).2.1, thin.2, by decide⟩

end Sharing
end Msverify.K3.Historical.Parallel
