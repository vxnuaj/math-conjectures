import Completion.Selection
/-! The simultaneous comparison in (26) with no minimum-atom factor.
A history records the actual ordered samples used in the reconstruction. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist Leave
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i)) {m : ℕ}

theorem empirical_min {A : Type} [Fintype A] (hm : 0 < m) (x : Fin m → A)
    (a : A) (ha : 0 < (empirical hm x).p a) :
    1 ≤ (m:ℝ) * (empirical hm x).p a := by
  obtain ⟨j,rfl⟩ := (empirical_support hm x a).mp ha
  rw [mul_comm,← div_le_iff₀ (by positivity : (0:ℝ) < m)]
  simp only [empirical]
  exact (if_pos (rfl : x j = x j)).symm.le.trans
    (single_le_sum (f := fun l => if x l = x j then 1/(m:ℝ) else 0) (fun _ _ => by split <;> positivity) (mem_univ j))

/-- Every step removes one unsampled axis and uses only its sampled bits. -/
inductive History (D : Finset I) (S : Rel V) (hm : 0 < m) :
    ℕ → Finset I → (∀ i, Dist (V i)) → Rel V → Prop
  | start : History D S hm 0 D w S
  | next {h : ℕ} {s : Finset I} {v : ∀ i, Dist (V i)} {P : Rel V} {i : I}
      (prev : History D S hm h (insert i s) v P)
      (hi : i ∉ s) (u : Fin m → V i) (F : V i → (V i → Prop) → Prop)
      (hs : Compression.uses i (univ.image u) F)
      (selected : risk (update v i (empirical hm u)) S ≤ 2 * risk v S) :
      History D S hm (h+1) s (update v i (empirical hm u)) (extend i F P)

variable {w} {D : Finset I} {S P : Rel V} {h : ℕ} {s : Finset I} {v : ∀ i, Dist (V i)}
    {hm : 0 < m}

theorem History.untouched (b : History w D S hm h s v P) :
    ∀ j ∈ s, v j = w j := by
  induction b with
  | start => exact fun _ _ => rfl
  | @next _ _ _ _ i _ hi _ _ _ _ ih =>
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    exact (update_of_ne ne _ _).trans (ih _ (mem_insert_of_mem hj))

theorem History.scale (b : History w D S hm h s v P) :
    risk v S ≤ 2^h * risk w S ∧ control w s v P S ((m:ℝ)^h) := by
  induction b with
  | start =>
    simp only [pow_zero,one_mul,le_refl,true_and]
    intro u z c
    have e : u = z := by
      funext j
      by_cases hj : j ∈ D
      · exact c.1 j hj
      exact (c.2 j hj).1.trans (c.2 j hj).2.symm
    rw [e,one_pow,one_mul]
  | @next h s v P i _ hi u F hs ha ih =>
    refine ⟨ha.trans ((mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_),?_⟩
    · ring
    rw [pow_succ]
    apply control_step w s v P S _ i hi _ _ (empirical_min hm u) F hs.1 _ ih.2
    intro a x y g
    refine hs.2 a x y fun b hb => g b ?_
    exact (empirical_support hm u b).mpr (by simpa using hb)

/-- Both inequalities hold for every intermediate step. The second
persists under arbitrary common changes on all remaining axes. -/
theorem History.invariant (b : History w D S hm h s v P) :
    risk v S ≤ 2^h * risk w S ∧ risk w P ≤ (m:ℝ)^(2*h) * risk v S ∧
      ∀ u z, coupled w s v u z → risk u P ≤ (m:ℝ)^(2*h) * risk z S := by
  rw [Nat.mul_comm 2 h,pow_mul]
  exact ⟨b.scale.1,b.scale.2 _ _ ⟨fun i hi => (b.untouched i hi).symm,fun _ _ => ⟨rfl,rfl⟩⟩,
    b.scale.2⟩

end Ferrers.Stab
