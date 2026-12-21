import Covering.EvenMean

/-! Matching upper bound and the asymptotic minimum number of even
induced subsets over all simple graphs on d vertices. -/
open Finset Filter Topology
noncomputable section
namespace Polar.Graph
open Ternary

variable {d : ℕ}

lemma pairs (d : ℕ) :
    ∑ H : Adj d, (evenSets (undirected H)).card =
    ∑ S ∈ (univ : Finset (Fin d)).powerset, (accepts S).card := by
  classical
  have eq (H : Adj d) : (evenSets (undirected H)).card =
      ∑ S ∈ (univ : Finset (Fin d)).powerset, if S ∈ evenSets (undirected H) then 1 else 0 := by
    have hs : evenSets (undirected H) ⊆ (univ : Finset (Fin d)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    rw [sum_ite_mem,inter_eq_right.mpr hs]
    simp
  rw [sum_congr rfl (fun H _ => eq H),sum_comm]
  exact sum_congr rfl fun S _ => (card_filter ..).symm

lemma contribution (S : Finset (Fin d)) :
    2^d * (accepts S).card + (if S = ∅ then 2^d*Fintype.card (Adj d) else 0) ≤
      2*Fintype.card (Adj d)*2^(d-S.card) := by
  by_cases e : S = ∅
  · subst S
    simp only [if_true,card_empty,Nat.sub_zero]
    have hh := Nat.mul_le_mul_left (2^d) (card_le_univ (accepts (∅ : Finset (Fin d))))
    nlinarith
  have hs : S.card ≤ d := by simpa using card_le_univ S
  have h := Nat.mul_le_mul_right (2^(d-S.card)) (count_graphs S)
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hs] at h
  rwa [if_neg e,add_zero]

theorem kuang_wang (d : ℕ) :
    ∃ G : Adj d, Simple G ∧ 2^d*((evenSets G).card+1) ≤ 2*3^d := by
  have he := sum_le_sum (s := (univ : Finset (Fin d)).powerset)
    (fun S _ => contribution S)
  have hh : ∑ S ∈ (univ : Finset (Fin d)).powerset, 2^(d-S.card) = 3^d :=
    by exact_mod_cast weight1 d
  rw [sum_add_distrib,← mul_sum,← pairs,sum_ite_eq',if_pos (by simp),← mul_sum,hh] at he
  by_contra! hn
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Adj d))
    (fun H _ => hn _ (simple H))
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_add_distrib,sum_const,
    card_univ,smul_eq_mul,mul_one] at h
  apply h.not_ge
  rw [mul_add,mul_left_comm]
  exact he.trans (by ring_nf; exact le_rfl)

def least (d : ℕ) :=
  minimum fun S : Finset (Finset (Fin d)) => ∃ G : Adj d, Simple G ∧ S = evenSets G

theorem limit :
    Tendsto (fun d : ℕ => (2:ℝ)^d*least d/3^d) atTop (𝓝 2) := by
  have hlo : 0 ≤ loss := by unfold loss; positivity
  have hhi : loss < 1 := by
    rw [loss,div_lt_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := (tendsto_const_nhds (x := (2:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlo hhi)
  rw [sub_zero] at h
  have each (d : ℕ) : 2-loss^d ≤ (2:ℝ)^d*least d/3^d ∧ (2:ℝ)^d*least d/3^d ≤ 2 := by
    obtain ⟨G,hg,hc⟩ := kuang_wang d
    obtain ⟨⟨S,⟨F,hf,rfl⟩,he⟩,hm⟩ := optimal
      (H := fun S => ∃ G : Adj d, Simple G ∧ S = evenSets G)
      (S := evenSets G) ⟨G,hg,rfl⟩
    change (evenSets F).card = least d at he
    change least d ≤ (evenSets G).card at hm
    refine ⟨by rw [← he]; exact even_bound hf,(div_le_iff₀ (by positivity)).mpr ?_⟩
    have hz := (Nat.mul_le_mul_left (2^d) (hm.trans (Nat.le_succ _))).trans hc
    exact_mod_cast hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun d => (each d).1) (fun d => (each d).2)

end Polar.Graph
