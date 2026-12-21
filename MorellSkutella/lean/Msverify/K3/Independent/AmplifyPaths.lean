/- Restrict paths to one of the two copies by checking unit divergences. -/
import Msverify.K3.Independent.AmplifyGraph

namespace Msverify.K3.Amplify
open Finset Vertex

variable {A V : Type} [DecidableEq V] [Fintype V] [DecidableEq A] [Fintype A]
  {u v : A → V} {s : V} {t : Fin 3 → V}

abbrev Triple (u v : A → V) (s : V) (t : Fin 3 → V) :=
  Routing (tail u s t) (head v s) (left s) (dest t)

variable (P : Triple u v s t)

theorem total_gate (i : Fin 3) :
    crossed (P i).flow + (P i).flow (gate 2) = 1 := by
  have h (w : V) := DirectedPath.div_flow _ _ (P i) (left w)
  have e := sum_congr (s₁ := univ) rfl (fun w _ => h w)
  have neq (w : V) := (separate w t i).symm
  simp only [div_left,endpointBalance,neq,if_false,sub_zero,left.injEq,sum_add_distrib,
    sum_div_eq_zero] at e
  simp at e
  unfold crossed
  omega

omit [Fintype V] in
theorem last_gate (i : Fin 3) :
    (P i).flow (gate 2) + (P i).flow (gate 5) = if i = 2 then 1 else 0 := by
  have h := DirectedPath.div_flow _ _ (P i) final
  rw [div_final] at h
  fin_cases i <;> simp [dest,endpointBalance] at h ⊢ <;> omega

def outlet : Fin 3 → Fin 6 := ![0,1,2]

theorem first_unit (i j : Fin 3) (huse : (P j).flow (gate (outlet i)) = 1) (w : V) :
    div u v (fun a => (P j).flow (fst a)) w = endpointBalance s (t i) 1 w := by
  have hs := total_gate P j
  unfold crossed at hs
  have h := DirectedPath.div_flow _ _ (P j) (left w)
  rw [div_left,endpointBalance,if_neg (separate w t j).symm,sub_zero] at h
  simp only [left.injEq] at h
  have h0 := (P j).flow_nonneg (gate 0)
  have h1 := (P j).flow_nonneg (gate 1)
  have h2 := (P j).flow_nonneg (gate 2)
  have h3 := (P j).flow_nonneg (gate 3)
  have h4 := (P j).flow_nonneg (gate 4)
  fin_cases i <;> simp [outlet] at huse <;> simp [endpointBalance] <;>
    split_ifs at h ⊢ <;> omega

theorem second_unit (huse : (P 2).flow (gate 5) = 1) (i : Fin 3) (w : V) :
    div u v (fun a => (P i).flow (snd a)) w = endpointBalance s (t i) 1 w := by
  have ht := total_gate P i
  have h := DirectedPath.div_flow _ _ (P i) (right w)
  rw [div_right] at h
  have hg := last_gate P i
  have h2 := (P i).flow_nonneg (gate 2)
  have h5 := (P i).flow_nonneg (gate 5)
  fin_cases i <;> simp [endpointBalance,dest] at h ht hg h2 h5 ⊢ <;> split_ifs at h ⊢ <;> linarith!

theorem second_route (D b : ℝ) (dag : IsRankedDAG u v) (sep : ∀ i, t i ≠ s)
    (huse : (P 2).flow (gate 5) = 1) :
    ∃ R : Routing u v s t, ∀ a,
      routingLoad u v (weights D b) R a =
      routingLoad (tail u s t) (head v s) (weights D b) P (snd a) := by
  choose R hR using fun i => exists_directedPath_eq_integerUnitFlow u v (sep i) dag
    (fun a => (P i).flow (snd a)) (fun a => (P i).flow_nonneg _) (second_unit P huse i)
  refine ⟨R,fun a => ?_⟩
  unfold routingLoad
  exact sum_congr rfl fun i _ => by rw [hR i a]

theorem first_route (D b : ℝ) (dag : IsRankedDAG u v) (sep : ∀ i, t i ≠ s)
    (huse : (P 2).flow (gate 2) = 1)
    (hocc : ∀ j : Fin 6, j = 0 ∨ j = 1 →
      0 < routingLoad (tail u s t) (head v s) (weights D b) P (gate j)) :
    ∃ R : Routing u v s t, ∀ a,
      routingLoad u v (weights D b) R a =
      routingLoad (tail u s t) (head v s) (weights D b) P (fst a) := by
  have bound (i : Fin 3) :
      (P i).flow (gate 0) + (P i).flow (gate 1) + (P i).flow (gate 2) ≤ 1 := by
    have h := total_gate P i
    have h3 := (P i).flow_nonneg (gate 3)
    have h4 := (P i).flow_nonneg (gate 4)
    unfold crossed at h
    omega
  have both (j : Fin 6) (hj : j = 0 ∨ j = 1) :
      (P 0).flow (gate j) = 1 ∨ (P 1).flow (gate j) = 1 := by
    have hn : (P 2).flow (gate j) = 0 := by
      have h := bound 2
      have h0 := (P 2).flow_nonneg (gate 0)
      have h1 := (P 2).flow_nonneg (gate 1)
      rcases hj with rfl|rfl <;> omega
    have hr := hocc j hj
    by_contra! hf
    have h0 := ((P 0).flow_eq_zero_or_one (gate j)).resolve_right hf.1
    have h1 := ((P 1).flow_eq_zero_or_one (gate j)).resolve_right hf.2
    simp [routingLoad,Fin.sum_univ_three,h0,h1,hn] at hr
  obtain ⟨σ,hσ,he⟩ : ∃ σ : Fin 3 → Fin 3,
      (∀ i, (P (σ i)).flow (gate (outlet i)) = 1) ∧
      (σ = ![0,1,2] ∨ σ = ![1,0,2]) := by
    have b0 := bound 0
    have b1 := bound 1
    have p0 := (P 0).flow_nonneg (gate 2)
    have p1 := (P 1).flow_nonneg (gate 2)
    rcases both 0 (Or.inl rfl) with h|h
    · have g := (both 1 (Or.inr rfl)).resolve_left (by omega)
      refine ⟨![0,1,2],?_,Or.inl rfl⟩
      intro i
      fin_cases i <;> simp [outlet,h,g,huse]
    · have g := (both 1 (Or.inr rfl)).resolve_right (by omega)
      refine ⟨![1,0,2],?_,Or.inr rfl⟩
      intro i
      fin_cases i <;> simp [outlet,h,g,huse]
  choose R hR using fun i => exists_directedPath_eq_integerUnitFlow u v (sep i) dag
    (fun a => (P (σ i)).flow (fst a)) (fun a => (P (σ i)).flow_nonneg _)
    (first_unit P i (σ i) (hσ i))
  refine ⟨R,fun a => ?_⟩
  simp only [routingLoad,Fin.sum_univ_three,← hR]
  rcases he with rfl|rfl <;> simp [weights]
  ring

end Msverify.K3.Amplify
