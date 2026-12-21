/- Forcing a single positive arc into a shifted count is possible.
Forcing a given final arc together with the endpoint link can fail. -/
import Msverify.K3.Independent.Suffix

namespace Msverify.K3.Independent.Suffix.Control
open Q2.JointFractional Finset

abbrev V := Fin 9
abbrev A := Fin 12

-- s, v, a, w, u, z, t₁, t₂, t₃
def tail : A → V := ![0,0,0,1,1,2,2,3,3,4,5,5]
def head : A → V := ![1,4,7,7,2,3,8,4,6,5,6,8]
def t : Fin 3 → V := ![6,7,8]
def d : Fin 3 → ℤ := ![10,10,7]
def x : A → ℤ := ![19,5,3,7,12,6,6,1,5,6,5,1]
def amounts : Fin 3 → A → ℤ :=
  ![![5,5,0,0,5,5,0,0,5,5,5,0],
    ![7,0,3,7,0,0,0,0,0,0,0,0],
    ![7,0,0,0,7,1,6,1,0,1,0,1]]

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

def P : DirectedPath tail head K.source (K.terminal 2) :=
  ⟨[0,4,5,7,9,11],by decide,by decide,rfl,rfl,by decide,by decide⟩

def good : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,4,5,8],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[2],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,4,6],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem input : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∀ a, 0 < X.aggregate a) ∧ K.d2 + K.d3 < X.aggregate 0 ∧
    X.aggregate 0 < 2*K.d2 ∧ OnlyHigh X 0 ∧ tail 0 = K.source ∧
    P.flow 0 = 1 ∧ P.flow 11 = 1 ∧ head 11 = K.terminal 2 := by
  have hd : K.d2 = 10 ∧ K.d3 = 7 := by
    change ((10 : ℤ) : ℝ) = 10 ∧ ((7 : ℤ) : ℝ) = 7
    norm_num
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,
    ?_,rfl,?_,?_,?_,?_,rfl,by decide,by decide,rfl⟩
  · norm_num [K3Instance.OpenRegime,K3Instance.rho2,K3Instance.m,K3Instance.e2,hd.1,hd.2]
  · intro a
    rw [data]
    exact_mod_cast (show ∀ a, 0 < x a by decide) a
  · rw [data,hd.1,hd.2]
    change (10:ℝ) + 7 < (19:ℤ)
    norm_num
  · rw [data,hd.1]
    change ((19:ℤ):ℝ) < 2 * 10
    norm_num
  · intro _ a _ ha
    rw [data,hd.1,hd.2] at ha
    exact (show ∀ a, 10 + 7 < x a → a = 0 by decide) a (by exact_mod_cast ha)

theorem works : FinalGood tail head X good ∧ Uses (I := K) 0 good := by
  refine ⟨fun a => ?_,by unfold Uses; decide +kernel⟩
  rw [routingLoad,Fin.sum_univ_three,data]
  change |(d 0 : ℝ)*(good 0).flow a + d 1*(good 1).flow a +
    d 2*(good 2).flow a - x a| ≤ (d 0 : ℝ)
  exact_mod_cast (show ∀ a, |d 0*(good 0).flow a + d 1*(good 1).flow a +
    d 2*(good 2).flow a - x a| ≤ d 0 by decide +kernel) a

theorem blocked (q : Routing tail head K.source K.terminal)
    (hq : (q 2).flow 0 = 1) (hf : 1 ≤ pathLoad q 11) : ¬ FinalGood tail head X q := by
  have hc (i : Fin 3) := crossing_identity tail head (q i).flow {8}
  have h (i : Fin 3) : (q i).flow 6 + (q i).flow 11 = if i = 2 then 1 else 0 := by
    specialize hc i
    simp_rw [(q i).div_flow] at hc
    rw [sum_endpointBalance,if_neg (by decide),
      show outCut tail head {8} = ∅ by decide +kernel,
      show inCut tail head {8} = {6,11} by decide +kernel,
      sum_empty,sum_insert (by decide),sum_singleton] at hc
    simp only [(show ∀ j, K.terminal j ∈ ({8} : Finset V) ↔ j = 2 by decide) i] at hc
    split_ifs at hc ⊢ <;> omega
  have h6 (i : Fin 3) := (q i).flow_nonneg 6
  have h11 (i : Fin 3) := (q i).flow_nonneg 11
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  unfold pathLoad at hf
  have f : (q 2).flow 11 = 1 := by
    have := h6 0
    have := h6 1
    have := h6 2
    omega
  have hw : 1 ≤ (q 2).flow 5 := by
    have c := crossing_identity tail head (q 2).flow {1,2,7}
    simp_rw [(q 2).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_neg (by decide),
      show outCut tail head {1,2,7} = {5,6} by decide +kernel,
      show inCut tail head {1,2,7} = {0,2} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_insert (by decide),sum_singleton] at c
    have := (q 2).flow_nonneg 2
    omega
  have hz : 1 ≤ (q 2).flow 9 := by
    have c := crossing_identity tail head (q 2).flow {5}
    simp_rw [(q 2).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_neg (by decide),
      show outCut tail head {5} = {10,11} by decide +kernel,
      show inCut tail head {5} = {9} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_singleton] at c
    have := (q 2).flow_nonneg 10
    omega
  have hex : 1 ≤ (q 0).flow 5 + (q 0).flow 9 := by
    have c := crossing_identity tail head (q 0).flow {0,1,2,4,7}
    simp_rw [(q 0).div_flow] at c
    rw [sum_endpointBalance,if_pos (by decide),if_neg (by decide),
      show outCut tail head {0,1,2,4,7} = {5,6,9} by decide +kernel,
      show inCut tail head {0,1,2,4,7} = {7} by decide +kernel,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,sum_singleton] at c
    have := (q 0).flow_nonneg 7
    have := h11 0
    omega
  intro hg
  have bound (a : A) (hx : x a = 6) (hc : 1 ≤ (q 2).flow a) : (q 0).flow a ≤ 0 := by
    have hu := (abs_le.mp (hg a)).2
    rw [routingLoad,Fin.sum_univ_three,data,hx] at hu
    change (d 0 : ℝ)*(q 0).flow a + d 1*(q 1).flow a + d 2*(q 2).flow a -
      (6:ℤ) ≤ (d 0 : ℝ) at hu
    have hi : 10*(q 0).flow a + 10*(q 1).flow a + 7*(q 2).flow a - 6 ≤ 10 := by
      exact_mod_cast hu
    have := (q 1).flow_nonneg a
    omega
  have := bound 5 rfl hw
  have := bound 9 rfl hz
  omega

theorem separation :
    (∃ g : Count X P, 2 ≤ g.value 0 ∧ 1 ≤ g.value 11) ∧
    (∀ g : Count X P, 1 ≤ g.value 11 → ¬ Linked g 0) ∧
    FinalGood tail head X good ∧ Uses (I := K) 0 good := by
  obtain ⟨_,_,he,hpos,hbig,_,ho,_,h0,h11,_⟩ := input
  refine ⟨one_edge X P he 0 11 h0 hbig h11 (hpos 11),?_,works⟩
  intro g hf h
  obtain ⟨q,hq,hg,hu⟩ := (linked_iff he g 0 h0 hbig ho).mp h
  rw [← hq] at hf
  exact blocked q hu.1 hf hg

end
end Msverify.K3.Independent.Suffix.Control
