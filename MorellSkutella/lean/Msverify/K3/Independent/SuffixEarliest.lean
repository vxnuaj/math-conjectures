/- A prescribed extension across two internal arcs can fail even when
the earliest reachable predecessor is unique. -/
import Msverify.K3.Independent.Ahead

namespace Msverify.K3.Independent.Suffix.Earliest

open Finset Omit Frontier Detour Q2.JointFractional

abbrev V := Fin 10
abbrev A := Fin 16

-- Vertices s, B, A, v, z, u, j, t₁, t₂, f=t₃.
-- The crossings are sj, Aj, vf and zu.
def tail : A → V := ![0,0,0,1,1,2,2,3,3,4,5,5,5,6,6,6]
def head : A → V := ![1,2,6,2,4,6,3,4,9,5,7,8,9,7,8,9]
def t : Fin 3 → V := ![7,8,9]
def d : Fin 3 → ℤ := ![10,10,7]
def x : A → ℤ := ![24,1,2,11,13,6,6,5,1,18,9,8,1,1,2,5]
def amounts : Fin 3 → A → ℤ :=
  ![![10,0,0,1,9,1,0,0,0,9,9,0,0,1,0,0],
    ![10,0,0,6,4,2,4,4,0,8,0,8,0,0,2,0],
    ![4,1,2,4,0,3,2,1,1,1,0,0,1,0,0,5]]
def C : Finset V := {0,1,2,3,4}
def y (i : A) : ℤ := early tail C x i

noncomputable section
def K : K3Instance tail head where
  source := 0
  terminal := t
  demand := fun i => d i
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := le_rfl
  demand_order₂₃ := by exact_mod_cast (show d 2 ≤ d 1 by decide)

def X : K3FractionalFlow tail head K where
  commodity i a := amounts i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ amounts j e by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (amounts j) w = endpointBalance 0 (t j) (d j) w :=
      by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

def guide : DirectedPath tail head K.source (K.terminal 2) :=
  ⟨[0,4,9,12],by decide,by decide,rfl,rfl,by decide,by decide⟩

def chosen : DirectedPath tail head 0 9 :=
  ⟨[1,6,8],by decide,by decide,rfl,rfl,by decide,by decide⟩

def light : DirectedPath tail head 0 9 :=
  ⟨[0,3,6,8],by decide,by decide,rfl,rfl,by decide,by decide⟩

def heavy : DirectedPath tail head 0 5 :=
  ⟨[0,4,9],by decide,by decide,rfl,rfl,by decide,by decide⟩

def good : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,4,9,10],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,4,9,11],by decide,by decide,rfl,rfl,by decide,by decide⟩
    light

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem positive (a : A) : 0 < X.aggregate a := by
  rw [data]
  exact_mod_cast (show ∀ i, 0 < x i by decide) a

theorem early_data (a : A) : early tail C X.aggregate a = (y a : ℝ) := by
  simp only [y,early,data]
  split <;> norm_num

theorem input : Split X C 9 ∧ 8 ∈ outCut tail head C ∧ head 8 ≠ head 9 ∧
    AllHigh X guide ∧ (2 : V) ∉ K.source :: guide.arcs.map head ∧
    (3 : V) ∉ K.source :: guide.arcs.map head ∧
    ((1 : V) ∈ K.source :: guide.arcs.map head) ∧
    BluePrefix.Input tail head 0 5 9 (early tail C X.aggregate) 10 7 (10-7) := by
  have hd : K.d2 = 10 ∧ K.d3 = 7 := by
    change ((10 : ℤ) : ℝ) = 10 ∧ ((7 : ℤ) : ℝ) = 7
    norm_num
  have hs : Split X C 9 := by
    refine ⟨rfl,by decide +kernel,by decide,by decide,by decide,by decide,?_⟩
    rw [data,hd.1,hd.2]
    change (10 : ℝ)+7 < (18:ℤ)
    norm_num
  refine ⟨hs,by decide +kernel,by decide,⟨fun i _ => positive i,?_⟩,
    by decide,by decide,by decide,?_⟩
  · intro a ha
    rw [data,hd.1,hd.2] at ha
    exact (show ∀ i, 10+7 ≤ x i → guide.flow i = 1 by decide +kernel) a (by exact_mod_cast ha)
  have hb := BluePrefix.full (hs.input (a := 8) (by decide +kernel) (positive _))
  rw [hd.1,hd.2] at hb
  exact hb

/-- Every topological order chooses sA over BA, and Av is forced
at the previous step. The positive arc sB witnesses reachability. -/
theorem earliest :
    head 1 = tail 6 ∧ head 6 = tail 8 ∧
    (∀ i, head i = tail 8 → i = 6) ∧
    (∀ i, head i = tail 6 → i ≠ 1 → i = 3) ∧
    tail 0 = tail 1 ∧ head 0 = tail 3 ∧ 0 < X.aggregate 0 ∧
    (∀ r : V → ℕ, (∀ i, r (tail i) < r (head i)) →
      ∀ i, head i = tail 6 → i ≠ 1 → r (tail 1) < r (tail i)) ∧
    Supported (early tail C X.aggregate) chosen ∧
    chosen.flow 1 = 1 ∧ chosen.flow 6 = 1 ∧ chosen.flow 8 = 1 := by
  refine ⟨rfl,rfl,by decide,by decide,rfl,rfl,positive _,?_,?_,by decide,by decide,by decide⟩
  · intro r hr i hi hne
    rw [(show ∀ i, head i = tail 6 → i ≠ 1 → i = 3 by decide) i hi hne]
    exact hr 0
  intro i hi
  rw [early_data]
  exact_mod_cast (show ∀ i, chosen.flow i = 1 → 0 < y i by decide +kernel) i hi

theorem works : Blue tail head 0 5 9 (early tail C X.aggregate) 10 7 ∧
    FinalGood tail head X good ∧ (good 2).flow 6 = 1 ∧ (good 2).flow 8 = 1 ∧
    (good 2).flow 3 = 1 ∧ (good 0).flow 9 = 1 ∧ (good 1).flow 9 = 1 := by
  have sh : Supported (early tail C X.aggregate) heavy := by
    intro i hi
    rw [early_data]
    exact_mod_cast (show ∀ i, heavy.flow i = 1 → 0 < y i by decide +kernel) i hi
  have sl : Supported (early tail C X.aggregate) light := by
    intro i hi
    rw [early_data]
    exact_mod_cast (show ∀ i, light.flow i = 1 → 0 < y i by decide +kernel) i hi
  refine ⟨⟨heavy,heavy,light,sh,sh,sl,fun i => ?_⟩,fun i => ?_,by decide,
    by decide,by decide,by decide,by decide⟩
  · rw [early_data]
    exact_mod_cast (show ∀ j, |10*heavy.flow j + 10*heavy.flow j + 7*light.flow j - y j| ≤ 10
      by decide +kernel) i
  rw [routingLoad,Fin.sum_univ_three,data]
  change |(d 0 : ℝ)*(good 0).flow i + d 1*(good 1).flow i +
    d 2*(good 2).flow i - x i| ≤ (d 0 : ℝ)
  exact_mod_cast (show ∀ j, |d 0*(good 0).flow j + d 1*(good 1).flow j +
    d 2*(good 2).flow j - x j| ≤ d 0 by decide +kernel) i

theorem heavy_cut (P : DirectedPath tail head 0 5) : P.flow 3 ≤ P.flow 6 := by
  have hc := crossing_identity tail head P.flow {2,6,7,8,9}
  simp_rw [P.div_flow] at hc
  rw [sum_endpointBalance,if_neg (by decide),if_neg (by decide),
    show outCut tail head {2,6,7,8,9} = {6} by decide +kernel,sum_singleton] at hc
  have hl := single_le_sum (f := P.flow) (fun i _ => P.flow_nonneg i)
    (show (3 : A) ∈ inCut tail head {2,6,7,8,9} by decide +kernel)
  omega

theorem light_cut (R : DirectedPath tail head 0 9)
    (ha : R.flow 1 = 1) (hg : R.flow 8 = 1) : R.flow 3 = 0 ∧ R.flow 6 = 1 := by
  constructor
  · have hc := crossing_identity tail head R.flow {0,1}
    simp_rw [R.div_flow] at hc
    rw [sum_endpointBalance,if_pos (by decide),if_neg (by decide),
      show inCut tail head {0,1} = ∅ by decide +kernel,sum_empty,
      ← add_sum_erase _ _ (show (1:A) ∈ outCut tail head {0,1} by decide +kernel)] at hc
    have hl := single_le_sum (f := R.flow) (fun i _ => R.flow_nonneg i)
      (show (3:A) ∈ (outCut tail head {0,1}).erase 1 by decide +kernel)
    have := R.flow_nonneg 3
    omega
  have hc := crossing_identity tail head R.flow {3}
  simp_rw [R.div_flow] at hc
  rw [sum_endpointBalance,if_neg (by decide),if_neg (by decide),
    show inCut tail head {3} = {6} by decide +kernel,sum_singleton] at hc
  have hl := single_le_sum (f := R.flow) (fun i _ => R.flow_nonneg i)
    (show (8:A) ∈ outCut tail head {3} by decide +kernel)
  have := R.flow_le_one 6
  omega

/-- Even without a support restriction, no two heavy paths to u
can accompany the earliest extension through sA and vf. -/
theorem blocked (P Q : DirectedPath tail head 0 5) (R : DirectedPath tail head 0 9)
    (ha : R.flow 1 = 1) (hg : R.flow 8 = 1) :
    ¬ ∀ i, |10*(P.flow i : ℝ) + 10*(Q.flow i : ℝ) + 7*(R.flow i : ℝ) -
      early tail C X.aggregate i| ≤ 10 := by
  intro hb
  have hi (i) : |10*P.flow i + 10*Q.flow i + 7*R.flow i - y i| ≤ 10 := by
    specialize hb i
    rw [early_data] at hb
    exact_mod_cast hb
  have h3 := hi 3
  have h6 := hi 6
  rw [show y 3 = 11 by decide] at h3
  rw [show y 6 = 6 by decide] at h6
  obtain ⟨r3,r6⟩ := light_cut R ha hg
  have := heavy_cut P
  have := heavy_cut Q
  rw [abs_le] at h3 h6
  omega

end
end Msverify.K3.Independent.Suffix.Earliest
