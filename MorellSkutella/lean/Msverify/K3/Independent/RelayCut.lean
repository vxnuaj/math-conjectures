/- Cut accounting for transporting a unit across increased upper bounds. -/
import Msverify.K3.Independent.Exchange
import Msverify.Shared.SSUF

namespace Msverify.K3.Relay
open Finset Exchange

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  {u v : A → V} {L U : A → ℤ} {B : V → ℤ} {Y N P : A → ℤ} {S : Finset V}
  {s i t : V} {e : A}

def UnitFlow (u v : A → V) (s t : V) (P : A → ℤ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∀ w, div u v P w = endpointBalance s t 1 w

def Minima (u v : A → V) (L U H : A → ℤ) (B : V → ℤ) (s i : V) (N : A → ℤ) :=
  Fits u v L H (fun w => B w + endpointBalance s i 1 w) N ∧
  ∀ M, Fits u v L H (fun w => B w + endpointBalance s i 1 w) M → excess N U ≤ excess M U

variable {H : A → ℤ}

omit [Fintype V] in
theorem delta (hY : Fits u v L U B Y)
    (hN : Fits u v L H (fun w => B w + endpointBalance s i 1 w) N) (S : Finset V) :
    (∑ a ∈ outCut u v S, (N a - Y a)) - (∑ a ∈ inCut u v S, (N a - Y a)) =
      (if s ∈ S then (1:ℤ) else 0) - if i ∈ S then 1 else 0 := by
  rw [sum_sub_distrib,sum_sub_distrib,← sum_endpointBalance]
  have hn := crossing_identity u v N S
  have hy := crossing_identity u v Y S
  simp_rw [hN.2] at hn
  simp_rw [hY.2] at hy
  rw [sum_add_distrib] at hn
  linarith

variable [DecidableEq A]

theorem tight (hY : Fits u v L U B Y) (wider : ∀ a, U a ≤ H a)
    (best : Minima u v L U H B s i N) (bad : U e < N e) :
    ∃ S : Finset V, s ∈ S ∧ i ∉ S ∧ e ∈ outCut u v S ∧
      (∀ a ∈ inCut u v S, N a = L a ∧ Y a = L a) ∧
      (∀ a ∈ outCut u v S, Y a = U a ∧ N a = U a + if a = e then 1 else 0) := by
  let T a := if a = e then N a-1 else max (N a) (U a)
  have hN := best.1
  have uT (a) : U a ≤ T a := by unfold T; split <;> subst_vars <;> omega
  have hT (a) : T a ≤ H a := by
    have := hN.1 a
    have := wider a
    unfold T; split <;> omega
  let B' w := B w + endpointBalance s i 1 w
  have zero : ∑ w, B' w = 0 := by
    have eq (w) : div u v N w = B' w := hN.2 w
    simp_rw [← eq]
    exact sum_div_eq_zero u v N
  have no : ¬ ∀ S : Finset V, (∑ w ∈ S, B' w) ≤
      (∑ a ∈ outCut u v S, T a) - ∑ a ∈ inCut u v S, L a := by
    intro cuts
    obtain ⟨M,hM,bM⟩ := boundedTransshipment_of_cut u v
      (fun a => (hY.1 a).1.trans ((hY.1 a).2.trans (uT a))) zero cuts
    apply (best.2 M ⟨fun a => ⟨(hM a).1,(hM a).2.trans (hT a)⟩,bM⟩).not_gt
    apply sum_lt_sum
    · intro a _
      have h := (hM a).2
      unfold T at h; split at h <;> omega
    refine ⟨e,mem_univ _,?_⟩
    have h := (hM e).2
    simp only [T,if_pos rfl] at h
    omega
  push Not at no
  obtain ⟨S,hS⟩ := no
  have bal : (∑ w ∈ S, B w) =
      (∑ a ∈ outCut u v S, Y a) - ∑ a ∈ inCut u v S, Y a := by
    simp_rw [← hY.2]; exact crossing_identity u v Y S
  simp only [B',sum_add_distrib,sum_endpointBalance] at hS
  have up (a) (_ : a ∈ outCut u v S) := (hY.1 a).2.trans (uT a)
  have lo (a) (_ : a ∈ inCut u v S) := (hY.1 a).1
  have a := sum_le_sum up
  have b := sum_le_sum lo
  have hs : s ∈ S := by by_contra h; rw [if_neg h] at hS; split at hS <;> omega
  have hi : i ∉ S := by intro h; rw [if_pos hs,if_pos h] at hS; omega
  rw [if_pos hs,if_neg hi] at hS
  have hy (r) (hr : r ∈ outCut u v S) : Y r = T r := by
    by_contra ne
    have := sum_lt_sum up ⟨r,hr,(up r hr).lt_of_ne ne⟩
    omega
  have hy' (r) (hr : r ∈ inCut u v S) : Y r = L r := by
    by_contra ne
    have := sum_lt_sum lo ⟨r,hr,(lo r hr).lt_of_ne (Ne.symm ne)⟩
    omega
  have high (r) (hr : r ∈ outCut u v S) :
      N r-Y r ≤ if r=e then 1 else 0 := by
    rw [hy r hr]; unfold T; split <;> omega
  have low (r) (hr : r ∈ inCut u v S) : 0 ≤ N r-Y r := by
    rw [hy' r hr]; exact sub_nonneg.mpr (hN.1 r).1
  have c := sum_le_sum high
  have d := sum_nonneg low
  have f := delta hY hN S
  rw [if_pos hs,if_neg hi] at f
  rw [sum_ite_eq'] at c
  have he : e ∈ outCut u v S := by by_contra h; rw [if_neg h] at c; omega
  rw [if_pos he] at c
  refine ⟨S,hs,hi,he,?_,?_⟩
  · intro r hr
    have h : N r-Y r ≤ ∑ j ∈ inCut u v S, (N j-Y j) := single_le_sum low hr
    have := hy' r hr
    have := hN.1 r
    omega
  intro r hr
  have e1 := hy r hr
  have e2 := hY.1 r
  have e3 := uT r
  refine ⟨by omega,?_⟩
  by_contra ne
  have lt := sum_lt_sum high ⟨r,hr,(high r hr).lt_of_ne (by omega)⟩
  rw [sum_ite_eq',if_pos he] at lt
  omega

end Msverify.K3.Relay
