/- Prescribing the augmentation path can defeat every choice of rounded
   total and decomposition, even on the support of the third flow. -/
import Msverify.K3.Live.Augment

namespace Msverify.K3.Augment.Control

open Q2.JointFractional

abbrev V := Fin 16
abbrev A := Fin 23
def tail : A → V := ![1,1,1,2,2,3,4,4,5,5,6,7,7,8,9,9,10,10,11,12,12,0,0]
def head : A → V := ![2,3,8,3,6,4,5,11,13,6,7,11,8,9,10,14,13,15,12,14,15,1,1]
def t : Fin 3 → V := ![13,14,15]
def d : Fin 3 → ℤ := ![9,9,4]
def amounts : Fin 3 → A → ℤ :=
  ![![1,5,3,1,0,6,6,0,6,0,0,0,0,3,3,0,3,0,0,0,0,9,0],
    ![6,0,3,5,1,5,0,5,0,0,1,1,0,3,0,3,0,0,6,6,0,1,8],
    ![2,2,0,0,2,2,1,1,0,1,3,2,1,1,1,0,0,1,3,0,3,4,0]]
def x : A → ℤ := ![9,7,6,6,3,13,7,6,6,1,4,3,1,7,4,3,3,1,9,6,3,14,8]

noncomputable section
def K : K3Instance tail head where
  source := 0
  terminal := t
  demand := fun i => d i
  dag := ⟨Fin.val,by decide⟩
  terminal_ne_source := by decide
  demand_pos i := by exact_mod_cast (show ∀ j, 0 < d j by decide) i
  demand_order₁₂ := by exact_mod_cast (show d 1 ≤ d 0 by decide)
  demand_order₂₃ := by exact_mod_cast (show d 2 ≤ d 1 by decide)

set_option maxHeartbeats 2000000 in
def X : K3FractionalFlow tail head K where
  commodity i a := amounts i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ amounts j e by decide) i a
  divergence i w := by
    have h : ∀ j z, div tail head (amounts j) z = endpointBalance 0 (t j) (d j) z := by
      decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem regime : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∃ e, K.d2 + K.d3 < X.aggregate e ∧ X.aggregate e < 2*K.d2) ∧
    ∀ e, 0 < X.aggregate e := by
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,?_,rfl,⟨21,?_⟩,?_⟩
  · change (0:ℝ) < (9:ℤ) - (⌊((9:ℤ):ℝ) / (4:ℤ)⌋:ℝ) * (4:ℤ)
    norm_num
  · rw [data]
    change ((9:ℤ):ℝ) + (4:ℤ) < (14:ℤ) ∧ ((14:ℤ):ℝ) < 2*((9:ℤ):ℝ)
    norm_num
  · intro e
    rw [data]
    exact_mod_cast (show ∀ a, 0 < x a by decide) e

abbrev Light := DirectedPath tail head K.source (K.terminal 2)

def bad : Light :=
  ⟨[21,1,5,6,9,10,12,13,14,17],by decide,by decide,rfl,rfl,by decide,by decide⟩
def good : Light :=
  ⟨[21,1,5,7,18,20],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem threads {P : Light} (h : P = bad ∨ P = good) : Strong X P := by
  have test : ∀ e, (P.flow e = 1 → 0 < amounts 2 e) ∧ (13 ≤ x e → P.flow e = 1) := by
    rcases h with rfl|rfl <;> decide +kernel
  constructor
  · intro e he
    change 0 < (amounts 2 e : ℝ)
    exact_mod_cast (test e).1 he
  · intro _ e _ he
    rw [data] at he
    apply (test e).2
    change ((9:ℤ):ℝ) + (4:ℤ) ≤ (x e : ℝ) at he
    exact_mod_cast he

theorem box_iff (P : Light) (N : A → ℤ) : Box X P N ↔
    ∀ a, x a + 5 * P.flow a < (N a + 1) * 9 ∧
    (N a - 1) * 9 < x a + 5 * P.flow a := by
  apply forall_congr'
  intro a
  have h : target X P a = ((x a : ℝ) + 5 * P.flow a) / 9 := by
    rw [target,data]
    change ((x a : ℝ) + ((9:ℤ) - (4:ℤ) : ℝ) * P.flow a) / (9:ℤ) = _
    norm_num
  rw [h,Int.floor_le_iff,Int.le_ceil_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<9),
      lt_div_iff₀ (by norm_num : (0:ℝ)<9)]
  norm_cast

/-- The total is pinned where the augmented mass is an exact multiple of 9. -/
theorem pinned {N : A → ℤ} (hb : Box X bad N) :
    N 0 = 1 ∧ N 5 = 2 ∧ N 10 = 1 ∧ N 14 = 1 ∧ N 18 = 1 ∧
      N 9 ≤ 1 ∧ N 12 ≤ 1 := by
  have row (i : A) (j : ℤ) (h : x i + 5 * bad.flow i = j) :
      j < (N i + 1) * 9 ∧ (N i - 1) * 9 < j := h ▸ (box_iff _ _ |>.mp hb i)
  have h₀ := row 0 9 (by decide)
  have h₅ := row 5 18 (by decide)
  have h₁₀ := row 10 9 (by decide)
  have h₁₄ := row 14 9 (by decide)
  have h₁₈ := row 18 9 (by decide)
  have h₉ := row 9 6 (by decide)
  have h₁₂ := row 12 6 (by decide)
  omega

/-- Five cuts suffice to express all contested counts using just r=N 9 and g=N 12. -/
theorem patterns {N : A → ℤ} (hb : Box X bad N)
    (hd : ∀ w, div tail head N w = allBalance K.source K.terminal w) :
    N 1 = 2 - N 9 ∧ N 6 = 2 - N 12 ∧ N 13 = N 9 + N 12 ∧
      N 20 = N 13 - 1 ∧ N 17 + N 20 = 1 := by
  have cut (S : Finset V) (a : ℤ) (O J : Finset A)
      (h : ∑ w ∈ S, allBalance K.source K.terminal w = a)
      (ho : outCut tail head S = O) (hj : inCut tail head S = J) :
      a = ∑ e ∈ O, N e - ∑ e ∈ J, N e := by
    rw [← ho,← hj,← crossing_identity,← h]
    simp_rw [hd]
  have h₁ := cut {2,3,6} 0 {5,10} {0,1,9} (by decide) (by decide +kernel) (by decide +kernel)
  have h₂ := cut {4,7,11} 0 {6,12,18} {5,10} (by decide) (by decide +kernel) (by decide +kernel)
  have h₃ := cut {0,1,2,3,6,8} 3 {5,10,13} {9,12} (by decide) (by decide +kernel) (by decide +kernel)
  have h₄ := cut {9,12,14} (-1) {14,20} {13,18} (by decide) (by decide +kernel) (by decide +kernel)
  have h₅ := cut {15} (-1) ∅ {17,20} (by decide) (by decide +kernel) (by decide +kernel)
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty] at h₁ h₂ h₃ h₄ h₅
  have := pinned hb
  omega

/-- A light path crossing a listed exit must return across one of the listed entries. -/
theorem returns (P : Light) :
    P.flow 1 ≤ P.flow 9 + P.flow 20 ∧ P.flow 6 ≤ P.flow 12 + P.flow 20 ∧
      P.flow 13 ≤ P.flow 17 := by
  have cut (S : Finset V) (e : A) (J : Finset A)
      (hs : K.source ∈ S) (ht : K.terminal 2 ∈ S)
      (he : e ∈ outCut tail head S) (hj : inCut tail head S = J) :
      P.flow e ≤ ∑ f ∈ J, P.flow f := by
    have hc := crossing_identity tail head P.flow S
    simp_rw [P.div_flow] at hc
    rw [sum_endpointBalance,if_pos hs,if_pos ht,sub_self,hj] at hc
    exact (Finset.single_le_sum (f := P.flow) (fun f _ => P.flow_nonneg f) he).trans_eq
      (sub_eq_zero.mp hc.symm)
  have h₁ := cut {0,1,2,6,7,8,9,10,15} 1 {9,20} (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h₂ := cut {0,1,2,3,4,8,9,10,15} 6 {12,20} (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have h₃ := cut {0,1,2,3,4,5,6,7,8,11,12,15} 13 {17} (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [Finset.sum_pair (by decide)] at h₁ h₂
  rw [Finset.sum_singleton] at h₃
  exact ⟨h₁,h₂,h₃⟩

/-- On at least one of the three mid arcs the two heavy demands travel alone. -/
theorem collision (p : Routing tail head K.source K.terminal)
    (hb : Box X bad (pathLoad p)) :
    ∃ e, x e = 7 ∧ (p 0).flow e = 1 ∧ (p 1).flow e = 1 ∧ (p 2).flow e = 0 := by
  have h := patterns hb (div_pathLoad p)
  have limits := pinned hb
  obtain ⟨h₁,h₂,h₃⟩ := returns (p 2)
  have lower (e) : 0 ≤ pathLoad p e :=
    add_nonneg (add_nonneg ((p 0).flow_nonneg e) ((p 1).flow_nonneg e)) ((p 2).flow_nonneg e)
  have upper (e) : (p 2).flow e ≤ pathLoad p e :=
    le_add_of_nonneg_left (add_nonneg ((p 0).flow_nonneg e) ((p 1).flow_nonneg e))
  have hcase : (pathLoad p 1 = 2 ∧ (p 2).flow 1 ≤ 0) ∨
      (pathLoad p 6 = 2 ∧ (p 2).flow 6 ≤ 0) ∨
      (pathLoad p 13 = 2 ∧ (p 2).flow 13 ≤ 0) := by
    have := lower 20
    have := upper 9
    have := upper 12
    have := upper 20
    have := upper 17
    omega
  have fail (e : A) (he : pathLoad p e = 2 ∧ (p 2).flow e ≤ 0) :
      (p 0).flow e = 1 ∧ (p 1).flow e = 1 ∧ (p 2).flow e = 0 := by
    unfold pathLoad at he
    have := (p 0).flow_le_one e
    have := (p 1).flow_le_one e
    have := (p 2).flow_nonneg e
    omega
  rcases hcase with h'|h'|h'
  · exact ⟨1,rfl,fail 1 h'⟩
  · exact ⟨6,rfl,fail 6 h'⟩
  · exact ⟨13,rfl,fail 13 h'⟩

theorem failure : ¬ Works X bad := by
  rintro ⟨_,hb,p,rfl,hg⟩
  obtain ⟨e,he,h₀,h₁,h₂⟩ := collision p hb
  have h := hg e
  rw [routingLoad,Fin.sum_univ_three,data,he,h₀,h₁,h₂] at h
  change |((9:ℤ):ℝ)*(1:ℤ) + (9:ℤ)*(1:ℤ) + (4:ℤ)*(0:ℤ) - (7:ℤ)| ≤ ((9:ℤ):ℝ) at h
  norm_num at h

/-- One decomposition of a count in the failing box. -/
def barred : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[21,1,5,6,8],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[21,1,5,7,18,19],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[22,0,4,10,12,13,14,17],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem inhabited : Box X bad (pathLoad barred) := by
  rw [box_iff]
  decide +kernel

/-- A different augmentation admits a successful decomposition. -/
def route : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[21,0,3,5,6,8],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[22,2,13,15],by decide,by decide,rfl,rfl,by decide,by decide⟩ good

theorem success : Works X good := by
  refine ⟨pathLoad route,?_,route,rfl,fun a => ?_⟩
  · rw [box_iff]
    decide +kernel
  rw [data,routingLoad,Fin.sum_univ_three]
  change |(d 0 : ℝ)*(route 0).flow a + d 1*(route 1).flow a +
    d 2*(route 2).flow a - x a| ≤ (d 0 : ℝ)
  exact_mod_cast (show ∀ e, |d 0*(route 0).flow e + d 1*(route 1).flow e +
    d 2*(route 2).flow e - x e| ≤ d 0 by decide +kernel) a

theorem both : Strong X bad ∧ Strong X good ∧ Box X bad (pathLoad barred) ∧
    ¬ Works X bad ∧ Works X good :=
  ⟨threads (Or.inl rfl), threads (Or.inr rfl), inhabited, failure, success⟩

/-- An arbitrary supported threading cannot be prescribed first. -/
theorem refutation : ¬ ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (u v : E → W) (I : K3Instance u v) (Y : K3FractionalFlow u v I),
    Function.Injective I.terminal → I.OpenRegime → I.d1 = I.d2 →
    (∃ e, I.d2 + I.d3 < Y.aggregate e ∧ Y.aggregate e < 2*I.d2) →
    (∀ e, 0 < Y.aggregate e) →
    ∀ Q : DirectedPath u v I.source (I.terminal 2), Strong Y Q → Works Y Q := by
  intro h
  obtain ⟨hi,ho,he,hx,hp⟩ := regime
  exact failure (h V A tail head K X hi ho he hx hp bad both.1)

end

end Msverify.K3.Augment.Control
