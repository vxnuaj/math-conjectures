import Completion.Iteration

/-! The estimate immediately after (26). The lower bound on a background
atom enters the strict cutoff, but not the comparison with the sampled law. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist Leave
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] {w v : ∀ i, Dist (V i)} {m : ℕ}
  {D s : Finset I} {S P : Rel V} {h : ℕ} {hm : 0 < m} {k : ℝ}

theorem History.parameters (b : History w D S hm h s v P)
    (hg : grain w D k) (hr : ready w D S k m) :
    h + s.card = D.card ∧ grain v s (k * (m:ℝ)^h) ∧ ready v s S (k * (m:ℝ)^h) m := by
  induction b with
  | start => simp [hg,hr]
  | @next h s v P i _ hi u _ _ ha ih =>
    rw [card_insert_of_notMem hi] at ih
    rw [pow_succ,← mul_assoc]
    exact ⟨by omega,grain_step v i hi _ m (empirical_min hm u) ih.2.1,
      ready_step v s S _ m i hi _ ih.2.2 ha⟩

theorem History.comparison {i : I} (hi : i ∉ s)
    (b : History w D S hm h (insert i s) v P) (hk : 0 < k)
    (hg : grain w D k) (hr : ready w D S k m) (u : Fin m → V i)
    (ha : risk (update v i (empirical hm u)) S ≤ 2 * risk v S) (j : I) :
    let q := empirical hm u
    let z := update v i q
    incoherent w (profile i q P) j ≤ (m:ℝ)^(2*(h+1)) * risk z S ∧
    (m:ℝ)^(2*(h+1)) * risk z S < 1 / (k^2 * (2*(m:ℝ)^2)^(D.card-h-1)) ∧
    (h+1 = D.card → incoherent w (profile i q P) j = 0) := by
  intro q z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq := empirical_min hm u
  have c : coupled w s v w v := ⟨fun j hj =>
    (b.untouched j (mem_insert_of_mem hj)).symm,fun _ _ => ⟨rfl,rfl⟩⟩
  have le : incoherent w (profile i q P) j ≤ (m:ℝ)^(2*(h+1)) * risk z S := by
    refine (cross_risk w P i q m hq j).trans ?_
    refine (mul_le_mul_of_nonneg_left (b.invariant.2.2 _ _
      (coupled_update w s v w v c i q)) (sq_nonneg (m:ℝ))).trans_eq ?_
    unfold z
    rw [mul_add,mul_one,pow_add]
    ring
  obtain ⟨hc,g,r⟩ := b.parameters hg hr
  rw [card_insert_of_notMem hi] at hc
  have nr := ready_step v s S _ m i hi q r ha
  refine ⟨le,?_,?_⟩
  · rw [show D.card-h-1 = s.card by omega,lt_div_iff₀ (by positivity)]
    refine lt_of_eq_of_lt ?_ nr
    unfold z
    rw [mul_comm 2 (h+1),pow_mul,pow_succ (m:ℝ) h]
    ring
  intro last
  have he : s = ∅ := card_eq_zero.mp (by omega)
  subst s
  have zero : risk z S = 0 := grid_zero z (grain_step v i hi q m hq g) S
    (by simpa only [ready,card_empty,pow_zero,one_mul] using nr)
  rw [zero,mul_zero] at le
  exact le.antisymm (Dist.nonneg _ fun _ => Dist.nonneg _ fun _ => mass_nn _ _)

end Ferrers.Stab
