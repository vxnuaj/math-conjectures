/- A fixed guide can fail even with weak unit windows when the third
path must use a specified source arc. No restriction on the final arc. -/
import Msverify.K3.Independent.Suffix

namespace Msverify.K3.Independent.Suffix.Guide

open Q2.JointFractional Finset
abbrev V := Fin 10
abbrev A := Fin 14
-- s, v, u, c, C, x, X, t₁, t₂, t₃
def tail : A → V := ![0,0,0,1,1,2,2,3,4,4,4,5,6,6]
def head : A → V := ![1,5,9,3,2,3,5,4,7,8,5,6,7,9]
def t : Fin 3 → V := ![7,8,9]
def d : Fin 3 → ℤ := ![12,12,9]
def x : A → ℤ := ![22,5,6,11,11,9,2,20,7,12,1,8,5,3]
def amounts : Fin 3 → A → ℤ :=
  ![![7,5,0,7,0,0,0,7,7,0,0,5,5,0],
    ![12,0,0,3,9,9,0,12,0,12,0,0,0,0],
    ![3,0,6,1,2,0,2,1,0,0,1,3,0,3]]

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
  ⟨[0,3,7,10,11,13],by decide,by decide,rfl,rfl,by decide,by decide⟩

def good : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,4,5,7,8],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,3,7,9],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,4,6,11,13],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem input : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∀ a, 0 < X.aggregate a) ∧ K.d2 + K.d3 < X.aggregate 0 ∧
    X.aggregate 0 < 2*K.d2 ∧ OnlyHigh X 0 ∧ tail 0 = K.source ∧
    P.flow 0 = 1 ∧ (∀ a, P.flow a = 1 → 0 < X.commodity 2 a) ∧
    (∀ a, K.d2 + K.d3 ≤ X.aggregate a → a = 0) := by
  have hd : K.d2 = 12 ∧ K.d3 = 9 := by
    change ((12 : ℤ) : ℝ) = 12 ∧ ((9 : ℤ) : ℝ) = 9
    norm_num
  have hu : ∀ a, K.d2 + K.d3 ≤ X.aggregate a → a = 0 := by
    intro a ha
    rw [data,hd.1,hd.2] at ha
    exact (show ∀ a, 12 + 9 ≤ x a → a = 0 by decide) a (by exact_mod_cast ha)
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,
    ?_,rfl,?_,?_,?_,fun _ a _ h => hu a h.le,rfl,by decide,?_,hu⟩
  · norm_num [K3Instance.OpenRegime,K3Instance.rho2,K3Instance.m,K3Instance.e2,hd.1,hd.2]
  · intro a
    rw [data]
    exact_mod_cast (show ∀ a, 0 < x a by decide) a
  · rw [data,hd.1,hd.2]
    change (12:ℝ) + 9 < (22:ℤ)
    norm_num
  · rw [data,hd.1]
    change ((22:ℤ):ℝ) < 2 * 12
    norm_num
  · intro a ha
    change 0 < (amounts 2 a : ℝ)
    exact_mod_cast (show ∀ a, P.flow a = 1 → 0 < amounts 2 a by decide +kernel) a ha

theorem works : FinalGood tail head X good ∧ Uses (I := K) 0 good ∧
    (∃ g : Count X (good 2), pathLoad good = g.value) := by
  have test : ∀ a, |d 0*(good 0).flow a + d 1*(good 1).flow a +
      d 2*(good 2).flow a - x a| < d 0 := by decide +kernel
  refine ⟨fun a => ?_, by unfold Uses; decide +kernel, ?_⟩
  · rw [routingLoad,Fin.sum_univ_three,data]
    change |(d 0 : ℝ)*(good 0).flow a + d 1*(good 1).flow a +
      d 2*(good 2).flow a - x a| ≤ (d 0 : ℝ)
    exact_mod_cast (test a).le
  · have h (a : A) : ⌊shift X (good 2) a⌋ ≤ pathLoad good a ∧
        pathLoad good a ≤ ⌈shift X (good 2) a⌉ := by
      rw [Int.floor_le_iff,Int.le_ceil_iff,shift,data,div_lt_iff₀ K.d2_pos,
        lt_div_iff₀ K.d2_pos]
      change (x a : ℝ) + ((d 0 : ℝ) - d 2) * (good 2).flow a <
          (↑(pathLoad good a) + 1) * d 0 ∧
          (↑(pathLoad good a) - 1) * d 0 < (x a : ℝ) + ((d 0 : ℝ) - d 2) * (good 2).flow a
      exact_mod_cast (show ∀ a, x a + (d 0 - d 2) * (good 2).flow a <
          (pathLoad good a + 1) * d 0 ∧
          (pathLoad good a - 1) * d 0 < x a + (d 0 - d 2) * (good 2).flow a by decide +kernel) a
    exact ⟨⟨fun a => ⟨_,h a⟩,div_pathLoad good⟩,rfl⟩

theorem forced (q : Routing tail head K.source K.terminal)
    (hq : (q 2).flow 0 = 1) (hg : FinalGood tail head X q) : 2 ≤ pathLoad q 4 := by
  have upper (a : A) :
      12*(q 0).flow a + 12*(q 1).flow a + 9*(q 2).flow a - x a ≤ 12 := by
    have hu := (abs_le.mp (hg a)).2
    rw [routingLoad,Fin.sum_univ_three,data] at hu
    change (d 0 : ℝ)*(q 0).flow a + d 1*(q 1).flow a + d 2*(q 2).flow a -
      (x a : ℝ) ≤ (d 0 : ℝ) at hu
    exact_mod_cast hu
  have src : (q 2).flow 2 = 0 := by
    have c := crossing_identity tail head (q 2).flow {0}
    simp_rw [(q 2).div_flow] at c
    rw [sum_endpointBalance,if_pos (by decide),if_neg (by decide),
      show outCut tail head {0} = {0,1,2} by decide +kernel,
      show inCut tail head {0} = ∅ by decide +kernel,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,sum_empty] at c
    have := (q 2).flow_nonneg 1
    have := (q 2).flow_nonneg 2
    omega
  have red : 1 ≤ (q 2).flow 11 := by
    have c := crossing_identity tail head (q 2).flow {6,9}
    simp_rw [(q 2).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_pos (by decide),
      show outCut tail head {6,9} = {12} by decide +kernel,
      show inCut tail head {6,9} = {2,11} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_singleton] at c
    have := (q 2).flow_nonneg 12
    omega
  have hfirst : 1 ≤ (q 0).flow 7 := by
    have h := upper 11
    rw [show x 11 = 8 by rfl] at h
    have c := crossing_identity tail head (q 0).flow {4,6,7}
    simp_rw [(q 0).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_pos (by decide),
      show outCut tail head {4,6,7} = {9,10,13} by decide +kernel,
      show inCut tail head {4,6,7} = {7,11} by decide +kernel,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,
      sum_insert (by decide),sum_singleton] at c
    have := (q 1).flow_nonneg 11
    have := (q 0).flow_nonneg 9
    have := (q 0).flow_nonneg 10
    have := (q 0).flow_nonneg 13
    omega
  have hsecond : 1 ≤ (q 1).flow 7 := by
    have c := crossing_identity tail head (q 1).flow {4,8}
    simp_rw [(q 1).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_pos (by decide),
      show outCut tail head {4,8} = {8,10} by decide +kernel,
      show inCut tail head {4,8} = {7} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_singleton] at c
    have := (q 1).flow_nonneg 8
    have := (q 1).flow_nonneg 10
    omega
  have r : 1 ≤ (q 2).flow 4 := by
    have h := upper 7
    rw [show x 7 = 20 by rfl] at h
    have c := crossing_identity tail head (q 2).flow {1,3}
    simp_rw [(q 2).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_neg (by decide),
      show outCut tail head {1,3} = {4,7} by decide +kernel,
      show inCut tail head {1,3} = {0,5} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_insert (by decide),sum_singleton] at c
    have := (q 2).flow_nonneg 5
    omega
  have feed (i : Fin 3) : (q i).flow 7 ≤ (q i).flow 3 + (q i).flow 4 := by
    have c := crossing_identity tail head (q i).flow {2,3}
    simp_rw [(q i).div_flow] at c
    rw [sum_endpointBalance,if_neg (by decide),if_neg
        ((show ∀ j, K.terminal j ∉ ({2,3} : Finset V) by decide) i),
      show outCut tail head {2,3} = {6,7} by decide +kernel,
      show inCut tail head {2,3} = {3,4} by decide +kernel,
      sum_insert (by decide),sum_singleton,sum_insert (by decide),sum_singleton] at c
    have := (q i).flow_nonneg 6
    omega
  have hb := upper 3
  rw [show x 3 = 11 by rfl] at hb
  have := (q 2).flow_nonneg 3
  have := feed 0
  have := feed 1
  unfold pathLoad
  omega

theorem failure :
    ¬ ∃ q : Routing tail head K.source K.terminal,
      (q 2).flow 0 = 1 ∧ FinalGood tail head X q ∧
      ∀ a, |(pathLoad q a : ℝ) - shift X P a| ≤ 1 := by
  rintro ⟨q,hq,hg,h⟩
  have hf : (2 : ℝ) ≤ pathLoad q 4 := by exact_mod_cast forced q hq hg
  have hu := (abs_le.mp (h 4)).2
  rw [shift,data,show P.flow 4 = 0 by decide,show x 4 = 11 by rfl] at hu
  have hd : K.d2 = 12 := by change ((12:ℤ):ℝ) = 12; norm_num
  rw [hd] at hu
  norm_num at hu
  linarith

theorem no_link : ∀ g : Count X P, ¬ Linked g 0 := by
  obtain ⟨_,_,he,_,hbig,_,ho,_,hp,_⟩ := input
  intro g h
  obtain ⟨q,hq,hg,hu⟩ := (linked_iff he g 0 hp hbig ho).mp h
  have h1 := (small g 4).2.2 (by decide) (by
    rw [data,show x 4 = 11 by rfl]
    change ((11:ℤ):ℝ) ≤ (12:ℤ)
    norm_num)
  rw [← hq] at h1
  have := forced q hu.1 hg
  omega

end
end Msverify.K3.Independent.Suffix.Guide
