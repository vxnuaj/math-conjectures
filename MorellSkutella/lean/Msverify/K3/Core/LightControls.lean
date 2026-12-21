/- Two obstructions to the historical strict K34 assertion. -/
import Msverify.K3.Core.LightMass
import Msverify.K3.Core.HistoricalCounterexamples

namespace Msverify.K3.LightMass

open CoreCounterexamples.K42 CoreCounterexamples.K42.Vertex CoreCounterexamples.K42.Arc in
theorem no_heavy :
    let S : Finset Vertex := {t1}
    k3.OpenRegime ∧ k3.m = 2 ∧ s ∉ S ∧ outCut tail head S = ∅ ∧
    gamma k3 S flow.undiscountedLower = 1 ∧
    ((inCut tail head S).filter fun e => flow.undiscountedLower e ≠ 0) = ∅ ∧
    (∑ a ∈ (inCut tail head S).filter (fun e => flow.undiscountedLower e = 0),
        fractionalT3Carrier flow a) = 1 := by
  dsimp only
  refine ⟨regime_data.1,regime_data.2.1,by decide,by decide +kernel,?_⟩
  have hi : inCut tail head {t1} = {st1} := by decide +kernel
  have hg : flow.undiscountedLower st1 = 0 := by
    norm_num [K3FractionalFlow.undiscountedLower,K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,flow,commodity,commodityZ,x1Z,x2Z,x3Z,
      K3Instance.rho2,K3Instance.rho1,K3Instance.c,K3Instance.q,K3Instance.e2,K3Instance.e1,
      K3Instance.m,K3Instance.d1,K3Instance.d2,K3Instance.d3,k3,demand,demandZ]
  have hw := balance flow {t1} (by decide) (by decide +kernel)
  have hr : R k3 {t1} = 1 := by
    unfold R
    rw [regime_data.2.2.1]
    decide
  rw [hi,hr,Finset.sum_singleton,Int.cast_one] at hw
  simp [gamma,hi,hr,hg,hw,Finset.sum_filter]

namespace Failure

abbrev V := Fin 5
abbrev A := Fin 8
def tail : A → V := ![0,0,0,0,0,1,1,1]
def head : A → V := ![1,2,2,3,4,2,3,4]
def t : Fin 3 → V := ![2,3,4]
def d : Fin 3 → ℤ := ![16,12,8]
def amounts : Fin 3 → A → ℤ := ![![1,7,8,0,0,1,0,0],![9,0,0,3,0,0,9,0],![7,0,0,0,1,0,0,7]]
def x : A → ℤ := ![17,7,8,3,1,1,9,7]
def n : A → ℤ := ![2,1,0,0,0,1,1,0]
def l : A → ℤ := ![2,0,0,0,0,0,1,0]
def p : A → ℤ := ![0,0,0,0,1,0,0,0]
def S : Finset V := {1,2,3,4}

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

theorem regime : K.m = 1 ∧ K.q = 2 ∧ K.OpenRegime ∧ K.c = 8 ∧ K.rho1 = 0 ∧ K.e3 = 8 := by
  have h3 : K.d3 = 8 := by change ((8:ℤ):ℝ) = 8; norm_num
  unfold K3Instance.OpenRegime K3Instance.rho2 K3Instance.rho1 K3Instance.c K3Instance.e3
    K3Instance.e1 K3Instance.q K3Instance.e2 K3Instance.m
  rw [h3]
  norm_num [K3Instance.e2,K3Instance.m,K3Instance.d1,K3Instance.d2,K3Instance.d3,K,d]

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (amounts 0 a : ℝ) + amounts 1 a + amounts 2 a = _
  exact_mod_cast (show ∀ e, amounts 0 e + amounts 1 e + amounts 2 e = x e by decide) a

theorem offset (a : A) : X.roundedAggregate a + X.lowerWindow a = (x a : ℝ) := by
  have eq := X.windows.load_difference a
  rw [regime.2.2.2.2.1,zero_mul,zero_add,data] at eq
  rw [K3FractionalFlow.lowerWindow,regime.2.2.2.2.1,zero_mul,sub_zero,
    max_eq_left (mul_nonneg K.rho2_nonneg (X.normalized_nonneg 1 a))]
  linarith

theorem lower :
    X.undiscountedLower = l ∧
    ∃ P : DirectedPath tail head K.source (K.terminal 2),
      P.flow = p ∧ (∀ a ∈ P.arcs, 0 < X.commodity 2 a) ∧ X.discountedLower P = l := by
  obtain ⟨P,hP⟩ := exists_directedPath_eq_integerUnitFlow tail head (K.terminal_ne_source 2)
    K.dag p (by decide) (by decide +kernel)
  have hc (a : A) (j : ℤ) (hj : j = 0 ∨ j = p a) :
      ⌈max 0 ((x a : ℝ) - 8 * j - 8) / 8⌉ = l a := by
    rcases hj with rfl | rfl <;> fin_cases a <;> norm_num [x,l,p]
  refine ⟨?_,P,(funext hP).symm,?_,?_⟩
  · funext a
    rw [K3FractionalFlow.undiscountedLower,offset,regime.2.2.2.1]
    simpa using hc a 0 (Or.inl rfl)
  · intro a ha
    have h : p a = 1 := (hP a).trans ((P.flow_eq_one_iff_mem a).mpr ha)
    change (0:ℝ) < amounts 2 a
    exact_mod_cast (show ∀ a, p a = 1 → 0 < amounts 2 a by decide) a h
  · funext a
    rw [K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,regime.2.2.2.2.2,
      ← hP,regime.2.2.2.1,sub_add_eq_add_sub,offset]
    exact hc a _ (Or.inr rfl)

theorem feasible : (∀ a, l a ≤ n a) ∧ ∀ v, div tail head n v = lowerSupply tail head K v := by
  unfold lowerSupply
  rw [regime.2.1]
  decide +kernel

theorem violation :
    K.source ∉ S ∧ outCut tail head S = ∅ ∧
    gamma K S l = 1 ∧ ((inCut tail head S).filter (fun e => l e ≠ 0)) = {0} ∧
    (gamma K S l : ℝ) + ((inCut tail head S).filter (fun e => l e ≠ 0)).card <
      ∑ a ∈ (inCut tail head S).filter (fun e => l e = 0), fractionalT3Carrier X a := by
  have hg : gamma K S l = 1 := by
    unfold gamma R
    rw [regime.2.1]
    decide +kernel
  have hh : ((inCut tail head S).filter (fun e => l e ≠ 0)) = {0} := by decide +kernel
  have hl : ((inCut tail head S).filter (fun e => l e = 0)) = {1,2,3,4} := by decide +kernel
  refine ⟨by decide,by decide +kernel,hg,hh,?_⟩
  rw [hg,hh,hl,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  unfold fractionalT3Carrier
  simp_rw [regime.2.1]
  have hm : ∀ a, (amounts 0 a : ℝ) = X.commodity 0 a ∧ (amounts 1 a : ℝ) = X.commodity 1 a :=
    fun _ => ⟨rfl,rfl⟩
  have h (a : A) (x y : ℤ) (h0 : amounts 0 a = x) (h1 : amounts 1 a = y) :
      2 * X.normalized 0 a + X.normalized 1 a = 2 * x / 16 + (y:ℝ) / 12 := by
    rw [K3FractionalFlow.normalized,K3FractionalFlow.normalized,← (hm a).1,← (hm a).2,h0,h1]
    norm_num [K,d]
    ring
  push_cast
  rw [h 1 7 0 rfl rfl,h 2 8 0 rfl rfl,h 3 0 3 rfl rfl,h 4 0 0 rfl rfl]
  norm_num

end
end Failure
end Msverify.K3.LightMass
