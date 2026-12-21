/- The floor/ceiling total in Direct need not permit any good labelling. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Direct.Failure

open Q2.JointFractional ExternalInputs

abbrev V := Fin 7
abbrev A := Fin 8
def tail : A → V := ![0,0,1,1,2,2,3,3]
def head : A → V := ![1,5,2,4,3,5,4,6]
def t : Fin 3 → V := ![4,5,6]
def d : Fin 3 → ℤ := ![5,5,2]
def amounts : Fin 3 → A → ℤ :=
  ![![5,0,3,2,3,0,3,0],![3,2,3,0,0,3,0,0],![2,0,2,0,2,0,0,2]]
def x : A → ℤ := ![10,2,8,2,5,3,3,2]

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

def X : K3FractionalFlow tail head K where
  commodity i a := amounts i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ amounts j e by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (amounts j) w = endpointBalance 0 (t j) (d j) w := by
      decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem band : K.d2 + K.d3 < X.aggregate 2 ∧ X.aggregate 2 < 2*K.d2 := by
  rw [data]
  change ((5:ℤ):ℝ) + (2:ℤ) < (8:ℤ) ∧ ((8:ℤ):ℝ) < 2*((5:ℤ):ℝ)
  norm_num

theorem regime : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∃ e, K.d2 + K.d3 < X.aggregate e ∧ X.aggregate e < 2*K.d2) ∧
    ∀ e, 0 < X.aggregate e := by
  refine ⟨fun i j => (show ∀ i j, t i = t j → i = j by decide) i j,?_,rfl,⟨2,band⟩,?_⟩
  · change (0:ℝ) < (5:ℤ) - (⌊((5:ℤ):ℝ) / (2:ℤ)⌋:ℝ) * (2:ℤ)
    norm_num
  · intro e
    rw [data]
    exact_mod_cast (show ∀ a, 0 < x a by decide) e

/-- Balance on {w,v,t₁,t₃}. Only two upper bounds are needed. -/
theorem bottleneck {N : A → ℤ} (h : ∀ v, div tail head N v = allBalance K.source K.terminal v)
    (hs : N 0 ≤ 2) (hu : N 4 ≤ 1) : N 2 ≤ 1 := by
  have hc := crossing_identity tail head N {1,3,4,6}
  simp_rw [h] at hc
  rw [show ∑ v ∈ ({1,3,4,6} : Finset V), allBalance K.source K.terminal v = -2 by decide +kernel,
      show outCut tail head {1,3,4,6} = {2} by decide +kernel,
      show inCut tail head {1,3,4,6} = {0,4} by decide +kernel,
      Finset.sum_singleton,Finset.sum_insert (by decide),Finset.sum_singleton] at hc
  omega

/-- The only exit of {s,w,t₁,t₂} is wu. -/
theorem no_cut {N : A → ℤ} (h : ∀ v, div tail head N v = allBalance K.source K.terminal v)
    (hs : N 0 ≤ 2) (hu : N 4 ≤ 1) :
    ¬ STCutCondition tail head K.source (K.terminal 2) 1 (available X N) := by
  intro test
  have hh := test {0,1,4,5} (by decide) (by decide)
  rw [show outCut tail head {0,1,4,5} = {2} by decide +kernel,
      Finset.sum_singleton,available] at hh
  have hb := bottleneck h hs hu
  split at hh
  · omega
  · exact ‹¬ Forbidden X N 2› ⟨by omega,band.1⟩

theorem impossible : ¬ ∃ N, Rounded X N ∧
    STCutCondition tail head K.source (K.terminal 2) 1 (available X N) := by
  rintro ⟨N,h,ht⟩
  apply no_cut h.divs _ _ ht
  · apply (h.thresholds 0).2.1
    rw [data]
    change ((10:ℤ):ℝ) ≤ 2*((5:ℤ):ℝ)
    norm_num
  · apply (h.thresholds 4).1
    rw [data]
    exact le_rfl

/-- The exact sufficient premise of EqualTop.of_cut_selection fails. -/
theorem refutation : ¬ ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (u v : E → W) (I : K3Instance u v) (Y : K3FractionalFlow u v I),
    Function.Injective I.terminal → I.OpenRegime → I.d1 = I.d2 →
    (∃ e, I.d2 + I.d3 < Y.aggregate e ∧ Y.aggregate e < 2*I.d2) →
    ∃ N, Rounded Y N ∧ STCutCondition u v I.source (I.terminal 2) 1 (available Y N) := by
  intro h
  obtain ⟨ht,ho,he,hb,_⟩ := regime
  exact impossible (h V A tail head K X ht ho he hb)

theorem no_label : ¬ ∃ N, Rounded X N ∧
    ∃ p : Routing tail head K.source K.terminal, pathLoad p = N ∧ FinalGood tail head X p := by
  rintro ⟨N,h,hp⟩
  exact impossible ⟨N,h,h.cut_iff.mp hp⟩

/-- Even a routing with no floor constraints must break one of the two ceilings. -/
theorem tradeoff (p : Routing tail head K.source K.terminal) (hg : FinalGood tail head X p) :
    2 < pathLoad p 0 ∨ 1 < pathLoad p 4 := by
  by_contra! h
  have hb := bottleneck (div_pathLoad p) h.1 h.2
  have hc := crossing_identity tail head (p 2).flow {0,1,4,5}
  simp_rw [(p 2).div_flow] at hc
  rw [sum_endpointBalance,if_pos (by decide),if_neg (by decide),
      show outCut tail head {0,1,4,5} = {2} by decide +kernel,Finset.sum_singleton] at hc
  have hn : 0 ≤ ∑ a ∈ inCut tail head {0,1,4,5}, (p 2).flow a :=
    Finset.sum_nonneg fun a _ => (p 2).flow_nonneg a
  have h0 := (p 0).flow_nonneg 2
  have h1 := (p 1).flow_nonneg 2
  unfold pathLoad at hb
  have hf := hg 2
  rw [routingLoad,Fin.sum_univ_three,data,show (p 0).flow 2 = 0 by omega,
      show (p 1).flow 2 = 0 by omega,show (p 2).flow 2 = 1 by omega] at hf
  change |((5:ℤ):ℝ)*(0:ℤ) + (5:ℤ)*(0:ℤ) + (2:ℤ)*(1:ℤ) - (8:ℤ)| ≤ ((5:ℤ):ℝ) at hf
  norm_num at hf

def first : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,3],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2,5],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2,4,7],by decide,by decide,rfl,rfl,by decide,by decide⟩

def second : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,2,4,6],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[1],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2,4,7],by decide,by decide,rfl,rfl,by decide,by decide⟩

def barred : Routing tail head K.source K.terminal :=
  triple (t := K.terminal)
    ⟨[0,3],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[1],by decide,by decide,rfl,rfl,by decide,by decide⟩
    ⟨[0,2,4,7],by decide,by decide,rfl,rfl,by decide,by decide⟩

theorem scaled (a : A) : z X a = (x a : ℝ)/5 := by
  rw [z,ForcedFull.mass,data]
  norm_num [K3Instance.d1,K3Instance.d2,K,d]

theorem rounded : Rounded X (pathLoad barred) := by
  refine ⟨fun a => ?_,div_pathLoad barred⟩
  rw [scaled,Int.floor_le_iff,Int.le_ceil_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<5),
      lt_div_iff₀ (by norm_num : (0:ℝ)<5)]
  exact_mod_cast (show ∀ a, x a < (pathLoad barred a+1)*5 ∧
    (pathLoad barred a-1)*5 < x a by decide) a

/-- Two witnesses. Each one preserves every floor and breaks just one ceiling. -/
theorem controls (p : Routing tail head K.source K.terminal) (e : A)
    (hp : (p = first ∧ e = 0) ∨ (p = second ∧ e = 4)) :
    FinalGood tail head X p ∧
    (∀ a, ⌊z X a⌋ ≤ pathLoad p a) ∧ (∀ a, pathLoad p a ≤ ⌈z X a⌉ ↔ a ≠ e) := by
  have test : ∀ a, |d 0*(p 0).flow a + d 1*(p 1).flow a + d 2*(p 2).flow a - x a| ≤ d 0 ∧
      x a < (pathLoad p a+1)*5 ∧ ((pathLoad p a-1)*5 < x a ↔ a ≠ e) := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩
  · rw [data,routingLoad,Fin.sum_univ_three]
    change |(d 0 : ℝ)*(p 0).flow a + d 1*(p 1).flow a + d 2*(p 2).flow a - x a| ≤ (d 0 : ℝ)
    exact_mod_cast (test a).1
  · rw [scaled,Int.floor_le_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<5)]
    exact_mod_cast (test a).2.1
  · rw [scaled,Int.le_ceil_iff,lt_div_iff₀ (by norm_num : (0:ℝ)<5)]
    exact_mod_cast (test a).2.2

theorem success : ∃ p : Routing tail head K.source K.terminal, FinalGood tail head X p :=
  ⟨first,(controls first 0 (Or.inl ⟨rfl,rfl⟩)).1⟩

end
end Msverify.K3.Direct.Failure
