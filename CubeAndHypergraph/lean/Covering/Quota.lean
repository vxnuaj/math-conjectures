import Covering.Margin

/-! Sufficient cost to handle all rows with more than Q eligible
clean subfaces. The size of the test pool includes the tags. -/
open Finset Real Classical
noncomputable section
namespace Cube.Focus

variable {I : Type} [Fintype I] [DecidableEq I]
  {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] [Fintype V]
  {d t l h b q e R : ℕ} [NeZero q] {p u C B Q : ℝ}

/-- The demand t refers to unweighted distinct subfaces. -/
def quota (q d l t h b R e : ℕ) (p Q : ℝ) : Prop :=
  ((t-1:ℕ):ℝ) ≤ Q ∧ (1 ≤ p ∨
    ∃ u C B : ℝ, 0 < p ∧ 0 < u ∧ 0 < C ∧ 0 ≤ B ∧ h ≤ b ∧
      (∀ j, weight q d h b j ≤ C) ∧
      (((R*(d-h)+e:ℕ):ℝ)*log 2)*C ≤ u*B ∧
      ((t-1:ℕ):ℝ)*C < size q d l h ∧
      (size q d l h:ℝ)*(((t-1:ℕ):ℝ)+B) ≤
        ((size q d l h:ℝ)-((t-1:ℕ):ℝ)*C)*(slope p u * Q))

omit [NeZero q] in
lemma quota.pos (z : quota q d l t h b R e p Q) : 0 < p := by
  rcases z.2 with he|⟨u,C,B,hp,_⟩
  · exact lt_of_lt_of_le one_pos he
  exact hp

lemma exponent (hc : 0 < C)
    (he : (((R*(d-h)+e:ℕ):ℝ)*log 2)*C ≤ u*B) :
    (2:ℝ)^(R*(d-h))*exp (-(u*(B/C))) ≤ 1/2^e := by
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,
    ← exp_log (show 0 < (2:ℝ)^_ by positivity),log_pow,← exp_add,exp_le_one_iff,
    ← sub_eq_add_neg,sub_nonpos,← mul_div_assoc,le_div_iff₀ hc]
  exact he

lemma quota.mass_le (v : I → V) (E : ℕ → Label V q → Prop)
    (s : Label V q → Bool) (hp : 0 < p) (hu : 0 < u)
    (hc : 0 < C) (hb : 0 ≤ B) (hl : h ≤ b)
    (hw : ∀ j, weight q d h b j ≤ C)
    (many : ((t-1:ℕ):ℝ)*C < size q d l h)
    (bound : (size q d l h:ℝ)*(((t-1:ℕ):ℝ)+B) ≤
      ((size q d l h:ℝ)-((t-1:ℕ):ℝ)*C)*(slope p u * Q))
    (D : Finset I) (hd : D.card = d) (x : I → Fin q)
    (low : ((row D x l).filter (picked v E d l h b p u B s)).card < t) :
    (mass v D x E l b:ℝ) ≤ Q := by
  subst d
  have z := (deficient hp.le hu.le hb hc.le hw hl low).trans bound
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left z (sub_pos.mpr many))
    (show 0 < slope p u by unfold slope; positivity)

theorem sample (v : I → V) (E : ℕ → Label V q → Prop) (S : Finset (Cell I q))
    (z : quota q d l t h b R e p Q)
    (small : ∀ A ∈ S, Indep v (bottom A) → (pool (lower v A)).card ≤ 2^R) :
    ∃ T ⊆ S, (T.card:ℝ) ≤ p * (S.filter (eligible v E)).card + (1/2^e)*S.card ∧
      ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, row D x l ⊆ S →
        (T ∩ row D x l).card < t → (mass v D x E l b:ℝ) ≤ Q := by
  by_cases one : 1 ≤ p
  · refine ⟨S.filter (eligible v E),filter_subset ..,?_,?_⟩
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
        (by positivity)
    intro D _ x sub low
    apply le_trans _ z.1
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_sub_one_of_lt low)
    apply card_le_card
    intro A hA
    obtain ⟨a,b⟩ := mem_filter.mp hA
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub a,b.2.2⟩,a⟩
  obtain ⟨u,C,B,hp,hu,hc,hb,hl,hw,ht,many,bound⟩ := z.2.resolve_left one
  obtain ⟨s,hs⟩ := choose v E S ⟨hp.le,(not_le.mp one).le⟩ hu.le hc hw B small l
  refine ⟨S.filter (picked v E d l h b p u B s),filter_subset ..,
    hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (exponent hc ht)
      (Nat.cast_nonneg _))),?_⟩
  intro D hd x sub low
  apply quota.mass_le v E s hp hu hc hb hl hw many bound D hd x
  apply lt_of_le_of_lt _ low
  exact card_le_card fun _ hA => mem_inter.mpr
    ⟨mem_filter.mpr ⟨sub (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩,(mem_filter.mp hA).1⟩
end Cube.Focus
