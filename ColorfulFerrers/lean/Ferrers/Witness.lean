import Ferrers.Specific
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}
variable {j : I}

theorem chosen_square (sup : Supported s P) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (a b : V i) (c d : V j) (hp : 0 < Hbox w o s P)
    (h : ¬step true i a b (step false j c d P) ≤ step false j c d (step true i a b P)) :
    minor w o s P / Hbox w o s P ≤ 1 - w.corr i a b * w.corr j c d := by
  rw [Pi.le_def] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  let y : Point V := fun k => if k ∈ (s.erase i).erase j then x k else o k
  have hy : y ∈ grid o ((s.erase i).erase j) := by
    rw [on_grid]
    intro k hk
    exact if_neg hk
  have e (u : V i) (v : V j) : P (update (update x j v) i u) ↔
      P (update (update y j v) i u) := by
    apply sup
    intro k hk
    by_cases ki : k = i
    · subst k; simp
    by_cases kj : k = j
    · subst k; simp [ki]
    simp [ki,kj,hk,y]
  replace h := h.not_ge
  simp only [step,Bool.false_eq_true,↓reduceIte,update_comm ne,e,le_Prop_eq] at h
  have ab : a ≠ b := by intro he;subst b;tauto
  have cd : c ≠ d := by intro he;subst d;tauto
  rw [Law.corr,Law.corr,if_neg ab,if_neg cd]
  refine mixed_bound w o hi hp (mem_erase.mpr ⟨ne.symm,hj⟩) ab hy _ (w.bounds j cd).1.le ?_
  unfold Opposite atLabel
  by_cases l : P (update (update y j c) i a)
  · exact ⟨c,d,by tauto,by tauto,by tauto,by tauto,le_rfl⟩
  · refine ⟨d,c,by tauto,by tauto,by tauto,by tauto,?_⟩
    simp only [Law.odds,mul_comm,le_refl]

variable (x y : Point V)

theorem high_square (sup : Supported s P) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (h : High w o x y s P) :
    step true i (x i) (y i) (step false j (x j) (y j) P) ≤
    step false j (x j) (y j) (step true i (x i) (y i) P) := by
  by_contra bad
  have lt := h.2.trans_le (chosen_square w o sup hi hj ne _ _ _ _ h.1 bad)
  have m : j ∈ s.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  rw [price,← prod_erase_mul _ _ hi,← prod_erase_mul _ _ m] at lt
  have l := (price_bounds w x y ((s.erase i).erase j)).2
  have r := (price_bounds w x y {i}).1
  have u := (price_bounds w x y {j}).1
  simp only [price,prod_singleton] at l r u
  linarith only [lt,mul_le_mul_of_nonneg_right l (mul_pos r u).le]

inductive Pick (x y : Point V) (q : Bool) : Finset I → Op V → Prop where
  | nil : Pick x y q ∅ id
  | snoc {s f} (h : Pick x y q s f) (i : I) (hi : i ∉ s) :
      Pick x y q (insert i s) (fun P => f (step q i (x i) (y i) P))

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem Pick.block {q : Bool} {t : Finset I} {A : Op V} (h : Pick x y q t A) :
    Block V q t A := by
  induction h with
  | nil => exact .nil
  | snoc _ i hi ih => exact ih.snoc i _ _ hi

def Pass (s : Finset I) (P : Rel V) :=
  ∀ ⦃t u : Finset I⦄ ⦃A B : Op V⦄, Pick x y true t A → Pick x y false u B →
    t ⊆ s → u ⊆ s → Disjoint t u → A (B P) ≤ B (A P)

theorem high_pass (s : Finset I) (P : Rel V) (sup : Supported s P) (h : High w o x y s P) :
    Pass x y s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    have red (q : Bool) (k : I) (hk : k ∈ s) := ih _ (erase_ssubset hk) _
      (sup.reduce q k (x k) (y k)) (high_step w o x y h hk q)
    intro t u A B ha hb ht hu hd
    cases ha with
    | nil => exact le_rfl
    | @snoc t A ha i hi =>
      obtain ⟨his, ts⟩ := insert_subset_iff.mp ht
      have iu : i ∉ u := fun m => disjoint_left.mp hd (by simp) m
      have tu : Disjoint t u := hd.mono_left (Finset.subset_insert _ _)
      have move : step true i (x i) (y i) (B P) ≤ B (step true i (x i) (y i) P) := by
        cases hb with
        | nil => exact le_rfl
        | @snoc u B hb j hj =>
          obtain ⟨hjs, us⟩ := insert_subset_iff.mp hu
          simp only [mem_insert, not_or] at iu
          refine le_trans (red false j hjs (.snoc .nil i (by simp)) hb
            (by simp [iu.1,his]) (Finset.subset_erase.mpr ⟨us,hj⟩) (by simp [iu.2]))
            ((Pick.block x y hb).mono (high_square w o x y sup his hjs iu.1 h))
      exact le_trans ((Pick.block x y ha).mono move) (red true i his ha hb
        (Finset.subset_erase.mpr ⟨ts,hi⟩) (Finset.subset_erase.mpr ⟨hu,iu⟩) tu)
end Ferrers
