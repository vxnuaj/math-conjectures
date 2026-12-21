/- Both outcomes for the residual cut test on one supported open instance. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Direct.Control

open Q2.JointFractional ExternalInputs

abbrev V := Fin 5
abbrev A := Fin 6
def tail : A → V := ![0,0,0,1,1,1]
def head : A → V := ![1,2,3,2,3,4]
def t : Fin 3 → V := ![2,3,4]
def d : Fin 3 → ℤ := ![5,5,2]
def amounts : Fin 3 → A → ℤ := ![![3,2,0,3,0,0],![3,0,2,0,3,0],![2,0,0,0,0,2]]
def x : A → ℤ := ![8,2,2,3,3,2]
def bad : A → ℤ := ![1,1,1,0,0,1]
def good : A → ℤ := ![2,0,1,1,0,1]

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
    have h : ∀ j w, div tail head (amounts j) w = endpointBalance 0 (t j) (d j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem regime : K.m = 2 ∧ K.q = 1 ∧ K.OpenRegime := by
  have h3 : K.d3 = 2 := by change ((2:ℤ):ℝ) = 2; norm_num
  unfold K3Instance.OpenRegime K3Instance.rho2 K3Instance.q K3Instance.e2 K3Instance.m
  rw [h3]
  norm_num [K3Instance.OpenRegime,K3Instance.rho2,K3Instance.q,K3Instance.e2,K3Instance.m,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,K,d]

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem both (N : A → ℤ) (hn : N = bad ∨ N = good) : Rounded X N := by
  refine ⟨fun a => ?_,?_⟩
  · have he : z X a = (x a : ℝ)/5 := by
      rw [z,ForcedFull.mass,data]
      norm_num [K3Instance.d1,K3Instance.d2,K,d]
    rw [he,Int.floor_le_iff,Int.le_ceil_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<5),
      lt_div_iff₀ (by norm_num : (0:ℝ)<5)]
    have H : ∀ a, x a < (N a+1)*5 ∧ (N a-1)*5 < x a := by rcases hn with rfl|rfl <;> decide
    exact_mod_cast H a
  · rcases hn with rfl|rfl <;> decide +kernel

theorem barred (a : A) : Forbidden X bad a ↔ a = 0 := by
  rw [Forbidden,data]
  change bad a = 1 ∧ ((d 0 : ℝ) + d 2 < x a) ↔ _
  exact_mod_cast (show ∀ a, bad a = 1 ∧ d 0 + d 2 < x a ↔ a = 0 by decide) a

theorem failure : ¬ ∃ p : Routing tail head K.source K.terminal,
    pathLoad p = bad ∧ FinalGood tail head X p := by
  rw [(both bad (Or.inl rfl)).cut_iff]
  intro h
  have ho : outCut tail head {0,2,3} = {0} := by decide +kernel
  have hh := h {0,2,3} (by decide) (by decide)
  rw [ho,Finset.sum_singleton,available,if_pos ((barred 0).mpr rfl)] at hh
  omega

theorem success : ∃ p : Routing tail head K.source K.terminal,
    pathLoad p = good ∧ FinalGood tail head X p := by
  have H := both good (Or.inr rfl)
  obtain ⟨p,hp⟩ := H.paths
  refine ⟨p,hp,(H.good_iff p hp).mpr fun a ha => ?_⟩
  have ha' := ha.2
  rw [data] at ha'
  have hb : d 0 + d 2 < x a := by
    change (d 0 : ℝ) + d 2 < x a at ha'
    exact_mod_cast ha'
  exact False.elim ((show ∀ e, good e = 1 → ¬ d 0 + d 2 < x e by decide) a ha.1 hb)

end
end Msverify.K3.Direct.Control
