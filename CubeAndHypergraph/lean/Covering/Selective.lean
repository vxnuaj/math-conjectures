import Covering.Confidence
import Covering.Cost

/-! Sampling restricted by a predicate on an actual label and the
number of fixed nonzero letters. Tests discard all nonsingletons. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube.Focus
variable {I : Type} [Fintype I] [DecidableEq I]
  {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] [Fintype V]
  {d l h b q a : ℕ} [NeZero q] {p u C B : ℝ}
  {v : I → V} {E : ℕ → Label V q → Prop}
  {A P : Cell I q} {D : Finset I} {x : I → Fin q}

def eligible (v : I → V) (E : ℕ → Label V q → Prop) (P : Cell I q) :=
  E (bottom P).card (label v P)

def excess (E : ℕ → Label V q → Prop) (d l h b a : ℕ)
    (p u : ℝ) (g : Cell (Fin (d-h)) q → Label V q) (s : Label V q → Bool) :=
  ∑ f ∈ layer (Fin (d-h)) q l,
    if solo (layer (Fin (d-h)) q l) g f ∧ E (a + (bottom f).card) (g f) then
      weight q d h b (h+(bottom f).card) * (slope p u - bit s (g f)) else 0

omit [AddCommGroup V] [Binary V] in
lemma excess_risk (E : ℕ → Label V q → Prop) (g : Cell (Fin (d-h)) q → Label V q)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hc : 0 < C) (hw : ∀ j, weight q d h b j ≤ C) (B : ℝ) :
    risk (fun _ : Label V q => p) (fun s => B < excess E d l h b a p u g s) ≤
    exp (-(u*(B/C))) := by
  unfold excess
  simp_rw [← sum_filter]
  apply test_bound _ g (fun f => weight q d h b (h+(bottom f).card)) _ hp hu hc
    (fun _ _ => ⟨weight_nn,hw _⟩)
  intro i hi j hj e
  exact (mem_filter.mp hj).2.1 i (mem_filter.mp hi).1 e

def alert (v : I → V) (E : ℕ → Label V q → Prop) (d l h b : ℕ)
    (p u B : ℝ) (s : Label V q → Bool) (A : Cell I q) :=
  Indep v (bottom A) ∧ ∃ r : Fin (d-h) → ↥(pool (lower v A)),
    B < excess E d l h b (bottom A).card p u
      (candidate (lower v A) (fun i => (r i).val)) s

def picked (v : I → V) (E : ℕ → Label V q → Prop) (d l h b : ℕ)
    (p u B : ℝ) (s : Label V q → Bool) (A : Cell I q) :=
  (eligible v E A ∧ s (label v A)) ∨ alert v E d l h b p u B s A

omit [Binary V] in
lemma alert_risk (v : I → V) (E : ℕ → Label V q → Prop)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hc : 0 < C) (hw : ∀ j, weight q d h b j ≤ C) (B : ℝ) {R : ℕ}
    (small : Indep v (bottom A) → (pool (lower v A)).card ≤ 2^R) :
    risk (fun _ => p) (fun s => alert v E d l h b p u B s A) ≤
      2^(R*(d-h)) * exp (-(u*(B/C))) := by
  by_cases hi : Indep v (bottom A)
  · let T := Fin (d-h) → ↥(pool (lower v A))
    let bad (r : T) (s : Label V q → Bool) := B < excess E d l h b (bottom A).card p u
      (candidate (lower v A) (fun i => (r i).val)) s
    have eq : (fun s => alert v E d l h b p u B s A) = fun s => ∃ r, bad r s := by
      funext; simp [alert,hi,bad,T]
    rw [eq]
    refine (Covers.Sample.union _ (fun _ => hp) bad).trans ?_
    apply le_trans (sum_le_sum (fun r _ => excess_risk E
      (candidate (lower v A) (fun i => (r i).val)) hp hu hc hw (l := l) (a := (bottom A).card) B))
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      Nat.cast_pow,pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast small hi) _) (exp_pos _).le
  simp only [alert,hi,false_and,risk,if_false,sum_const_zero]
  positivity

omit [Binary V] in
lemma choose (v : I → V) (E : ℕ → Label V q → Prop) (S : Finset (Cell I q))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hc : 0 < C) (hw : ∀ j, weight q d h b j ≤ C) (B : ℝ) {R : ℕ}
    (small : ∀ A ∈ S, Indep v (bottom A) → (pool (lower v A)).card ≤ 2^R)
    (l : ℕ) :
    ∃ s, ((S.filter (picked v E d l h b p u B s)).card:ℝ) ≤
      p * (S.filter (eligible v E)).card +
        (2^(R*(d-h)) * exp (-(u*(B/C)))) * S.card := by
  have hpr : ∀ _ : Label V q, p ∈ Set.Icc (0:ℝ) 1 := fun _ => hp
  obtain ⟨s,hs⟩ := average_risk (fun _ => p) hpr S (picked v E d l h b p u B)
  refine ⟨s,hs.trans ?_⟩
  rw [card_filter,Nat.cast_sum,mul_sum,mul_comm _ (S.card:ℝ),← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib]
  apply sum_le_sum
  intro A hA
  apply (risk_subadd hpr).trans
  refine add_le_add ?_ (alert_risk _ _ hp hu hc hw B (small A hA))
  by_cases h : eligible v E A
  · simp only [h,true_and,if_true,Nat.cast_one,mul_one]
    exact (risk_bit _).le
  simp [risk,h]

def loss (v : I → V) (D : Finset I) (E : ℕ → Label V q → Prop)
    (d l h b : ℕ) (p u B : ℝ) (s : Label V q → Bool) (P : Cell I q) :=
  (if Clean v D P ∧ eligible v E P then slope p u else 0) -
    (if picked v E d l h b p u B s P then 1 else 0)

lemma actual_loss (s : Label V q → Bool)
    (hp : 0 ≤ p) (hu : 0 ≤ u)
    {e : Fin (D.card-h) ↪ I} (hc : (dirs D A).card = D.card-h)
    (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ part D x l h) :
    (∑ P ∈ cont D A l, weight q D.card h b (level D P) *
      loss v D E D.card l h b p u B s P) ≤
      excess E D.card l h b (bottom A).card p u
        (candidate (lower v A) (actual (lower v A) v e)) s := by
  rw [excess,← cut_image hc he (read A),sum_image (cut_inj he ..),cut_image hc he]
  apply sum_le_sum
  intro P hP
  have a := (mem_part.mp ha).1
  have hlev := cont_level he hP
  have eq : (bottom A).card + (bottom (cut e P)).card = (bottom P).card := by
    have := level_eq a
    have := level_eq (cont_sub a hP)
    omega
  rw [eq,actual_eq v he a hP,hlev,(mem_part.mp ha).2]
  let good := Clean v D P ∧ eligible v E P
  have sw := slope_nn hp hu
  split
  next sel =>
    apply mul_le_mul_of_nonneg_left _ weight_nn
    unfold loss bit
    apply sub_le_sub (by split <;> first | exact le_rfl | exact sw)
    split
    next ht => rw [if_pos (show picked v E D.card l h b p u B s P from Or.inl ⟨sel.2,ht⟩)]
    split <;> norm_num
  next notsel =>
    have ng : ¬good := fun hg => notsel ⟨actual_solo hc he a hP hg.1,hg.2⟩
    unfold loss
    rw [if_neg ng]
    apply mul_nonpos_of_nonneg_of_nonpos weight_nn
    split <;> norm_num

end Cube.Focus
