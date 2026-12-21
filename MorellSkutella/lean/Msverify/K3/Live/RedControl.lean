/- A supported third path with a failing cut and another passing every cut. -/
import Msverify.K3.Live.RedCuts

namespace Msverify.K3.RedCuts.Control

open Q2.JointFractional

abbrev V := Fin 7
abbrev A := Fin 10
def tail : A → V := ![1,2,1,3,2,4,1,1,0,0]
def head : A → V := ![2,4,3,4,3,6,6,5,1,5]
def t : Fin 3 → V := ![4,5,6]
def d : Fin 3 → ℤ := ![20,20,12]
def f : Fin 3 → A → ℤ :=
  ![![10,10,10,10,0,0,0,0,20,0],![0,0,0,0,0,0,0,1,1,19],![1,0,0,1,1,1,11,0,12,0]]
def x : A → ℤ := ![11,10,10,11,1,1,11,1,33,19]
def bad : A → ℤ := ![1,0,0,1,1,1,0,0,1,0]
def paths : Fin 3 → A → ℤ :=
  ![![1,1,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0,1,0]]
def S : Finset V := {0,1,3,5,6}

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
  commodity i a := f i a
  nonneg i a := by exact_mod_cast (show ∀ j e, 0 ≤ f j e by decide) i a
  divergence i v := by
    have h : ∀ j w, div tail head (f j) w = endpointBalance 0 (t j) (d j) w := by decide +kernel
    rw [div_intCast,h]
    simp [endpointBalance,realEndpointBalance,K]

theorem data (a : A) : X.aggregate a = (x a : ℝ) := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (f 0 a : ℝ) + f 1 a + f 2 a = _
  exact_mod_cast (show ∀ e, f 0 e + f 1 e + f 2 e = x e by decide) a

theorem D : K.d2 = 20 ∧ K.d3 = 12 := by
  change ((20 : ℤ) : ℝ) = 20 ∧ ((12 : ℤ) : ℝ) = 12
  norm_num

theorem regime : Function.Injective K.terminal ∧ K.OpenRegime ∧ K.d1 = K.d2 ∧
    (∀ a, 0 < X.aggregate a) ∧ K.d2 + K.d3 < X.aggregate 8 ∧ X.aggregate 8 < 2*K.d2 := by
  have i : ∀ j k, t j = t k → j = k := by decide
  refine ⟨fun {j k} => i j k,?_,rfl,?_,?_⟩
  · norm_num [K3Instance.OpenRegime,K3Instance.rho2,K3Instance.m,K3Instance.e2,D.1,D.2]
  · intro a
    rw [data]
    exact_mod_cast (show ∀ e, 0 < x e by decide) a
  · rw [data]
    rw [D.1,D.2]
    change (20:ℝ) + 12 < (33:ℤ) ∧ ((33:ℤ) : ℝ) < 2*20
    norm_num

theorem fail_cut : ¬ Pass X (fun a => (bad a : ℝ)) S := by
  have ho : outCut tail head S = {0,3} := by decide +kernel
  have hi' : inCut tail head S = {4,5} := by decide +kernel
  rw [int_iff,ho,hi']
  have hS : (∑ v ∈ S, supply K v) = 1 := by decide +kernel
  rw [hS]
  have H : hi K.d2 K.d3 (X.aggregate 0) (bad 0) = 0 ∧ hi K.d2 K.d3 (X.aggregate 3) (bad 3) = 0 ∧
      lo K.d2 K.d3 (X.aggregate 4) (bad 4) = 0 ∧ lo K.d2 K.d3 (X.aggregate 5) (bad 5) = 0 := by
    simp_rw [data]
    change hi K.d2 K.d3 (11 : ℤ) 1 = 0 ∧ hi K.d2 K.d3 (11 : ℤ) 1 = 0 ∧ lo K.d2 K.d3 (1 : ℤ) 1 = 0 ∧ lo K.d2 K.d3 (1 : ℤ) 1 = 0
    norm_num [hi,lo,D.1,D.2]
  rw [Finset.sum_insert (by decide),Finset.sum_singleton,Finset.sum_insert (by decide),
    Finset.sum_singleton,H.1,H.2.1,H.2.2.1,H.2.2.2]
  norm_num

theorem rejected : ∃ P : DirectedPath tail head K.source (K.terminal 2),
    (∀ a, P.flow a = 1 → 0 < X.normalized 2 a) ∧
    ¬ ∃ q : Routing tail head K.source K.terminal, q 2 = P ∧ FinalGood tail head X q := by
  obtain ⟨P,hP⟩ := exists_directedPath_eq_integerUnitFlow tail head
    (K.terminal_ne_source 2) K.dag bad (by decide) (by decide +kernel)
  refine ⟨P,fun a ha => ?_,?_⟩
  · rw [← hP] at ha
    apply div_pos _ (K.demand_pos 2)
    change 0 < (f 2 a : ℝ)
    exact_mod_cast (show ∀ e, bad e = 1 → 0 < f 2 e by decide) a ha
  · rw [fixed X rfl]
    intro h
    specialize h S
    simp_rw [← hP] at h
    exact fail_cut h

theorem accepted : ∃ P : DirectedPath tail head K.source (K.terminal 2),
    (∀ a, P.flow a = 1 → 0 < X.normalized 2 a) ∧
    ∀ U, Pass X (fun a => (P.flow a : ℝ)) U := by
  have hp (i) := exists_directedPath_eq_integerUnitFlow tail head (K.terminal_ne_source i) K.dag
    (paths i) ((show ∀ i e, 0 ≤ paths i e by decide) i)
    ((show ∀ j w, div tail head (paths j) w = endpointBalance K.source (K.terminal j) 1 w
      by decide +kernel) i)
  choose p h using hp
  refine ⟨p 2,fun a ha => ?_,(fixed X rfl _).mp ⟨p,rfl,?_⟩⟩
  · rw [← h] at ha
    apply div_pos _ (K.demand_pos 2)
    change 0 < (f 2 a : ℝ)
    exact_mod_cast (show ∀ e, paths 2 e = 1 → 0 < f 2 e by decide) a ha
  · intro a
    rw [routingLoad,Fin.sum_univ_three,← h,← h,← h,data]
    change |(d 0 : ℝ) * _ + d 1 * _ + d 2 * _ - _| ≤ (d 0 : ℝ)
    exact_mod_cast (show ∀ e, |d 0 * paths 0 e + d 1 * paths 1 e + d 2 * paths 2 e - x e| ≤ d 0
      by decide +kernel) a

end
end Msverify.K3.RedCuts.Control
