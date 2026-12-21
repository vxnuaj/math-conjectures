import Ferrers.Bridge
import Completion.Shifted
import Completion.ChosenSplit

/-! The three-color equality example with incomparable slices. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type} {s : Finset I} {P : Rel V}

theorem antitone_ample [∀ i, LinearOrder (V i)] (h : Antitone P) : Ample s P :=
  monotone_ample (V := fun i => (V i)ᵒᵈ) (P := P) (fun _ _ le => h le)

theorem comparable_lines [∀ i, LinearOrder (V i)] {A B : Rel V} (ha : Antitone A)
    (hb : Antitone B) (j : I) (x : Point V) : ¬ Mixed A B j x := by
  rintro ⟨c,d,hc,hc',hd,hd'⟩
  have aux (u v : V j) (h : u ≤ v) : update x j u ≤ update x j v := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa using h
    · simp [hi]
  rcases le_total c d with h | h
  · exact hc' (hb (aux _ _ h) hd)
  · exact hd' (ha (aux _ _ h) hc)

section
variable [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V)

theorem ample_equality (ha : Ample s P) : minor w o s P = Hbox w o s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases hp : 0 < Hbox w o s P
    · exact box_glue w o hp ha.squares fun q i a b hi =>
        ih _ (erase_ssubset hi) (ha.reduce q i a b hi)
    exact le_antisymm (kernel_bound o _ w _) ((le_of_not_gt hp).trans (D_nn _ _ _ _))

theorem avoid_label (h : ∀ i, ∃ a : V i, ∀ x, ¬ P (update x i a)) : 0 < Hbox w o univ P := by
  refine prod_pos fun i _ => prod_pos fun x _ => sub_pos.mpr ?_
  obtain ⟨a,ha⟩ := h i
  refine lt_of_lt_of_le (sum_lt_sum ?_ ?_) (w.total i)
  · intro b _
    split
    · exact le_rfl
    · exact (w.pos i b).le
  · exact ⟨a,mem_univ _,by rw [if_neg (ha x)]; exact w.pos i a⟩

theorem common_order [∀ i, LinearOrder (V i)] {i : I} (hi : i ∈ s)
    (hp : 0 < Hbox w o s P) (h : ∀ a, Antitone (atLabel i a P)) :
    minor w o s P = Hbox w o s P := by
  have ht := (split_pos w o hi hp).1
  refine (split_iff w o hi hp).mpr ⟨fun a =>
    ⟨ample_equality w o (antitone_ample (h a)),ht a⟩, ?_⟩
  intro a b _
  have hsep : separated o s i P a b := fun j _ x _ => comparable_lines (h a) (h b) j x
  have pos := mul_pos (ht a) (ht b)
  rw [← separated_product w o hsep] at pos
  refine ⟨hsep, ⟨ample_equality w o (antitone_ample ?_),
    pos_of_mul_pos_left pos (H_nn _ _ _ _)⟩,
    ⟨ample_equality w o (antitone_ample ?_), pos_of_mul_pos_right pos (H_nn _ _ _ _)⟩⟩
  · exact fun _ _ le => Or.imp (h a le) (h b le)
  · exact fun _ _ le => And.imp (h a le) (h b le)
end

abbrev Three := fun _ : Fin 3 => Fin 3

/-- Labels 1,2,3 in the paper are indexed by 0,1,2. -/
def four : Rel Three := fun x =>
  (x 2 = 0 ∧ x 0 = 0 ∧ x 1 ≤ 1) ∨ (x 2 = 1 ∧ x 0 ≤ 1 ∧ x 1 = 0)

theorem four_slices (a : Fin 3) : Antitone (atLabel (V := Three) 2 a four) := by
  intro x y h
  have h₀ : x 0 ≤ y 0 := h 0
  have h₁ : x 1 ≤ y 1 := h 1
  simp [atLabel,four,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  unfold Three at *
  omega

theorem four_incomparable : ¬ nested univ four := by
  intro hn
  rcases hn 2 (mem_univ _) 0 1 with le | le
  · have h := le ![0,1,0]
    unfold atLabel four Three at h
    simp [Function.update] at h
  · have h := le ![1,0,0]
    unfold atLabel four Three at h
    simp [Function.update] at h

theorem four_positive (w : Law Three) (o : Point Three) : 0 < Hbox w o univ four := by
  apply avoid_label
  intro i
  refine ⟨2, fun x => ?_⟩
  unfold four Three
  fin_cases i <;> simp [Function.update]

theorem four_equality (w : Law Three) (o : Point Three) :
    0 < Hbox w o univ four ∧ minor w o univ four = Hbox w o univ four ∧ ¬nested univ four := by
  have hp := four_positive w o
  exact ⟨hp, common_order w o (mem_univ 2) hp four_slices, four_incomparable⟩

def increasing (ord : ∀ i, LinearOrder (V i)) (P : Rel V) : Prop :=
  ∀ x y : Point V, (∀ i, (ord i).le (x i) (y i)) → P x → P y

theorem increasing_nested (ord : ∀ i, LinearOrder (V i)) (h : increasing ord P) :
    nested s P := by
  letI := ord
  exact nested_monotone fun x y hxy => h x y hxy

theorem four_unshifted (ord : ∀ i, LinearOrder (Three i)) : ¬ increasing ord four :=
  fun h => four_incomparable (increasing_nested ord h)

/-- The original mass comparison is tight at positive density for every
    positive choice of vertex weights. The allowed family cannot be
    color-shifted in any orders of the three alphabets. -/
theorem four_tree (z : ∀ i, Three i → ℝ) (hz : ∀ i a, 0 < z i a) (o : Point Three) :
    0 < density (normal z hz) o univ four ∧
      mass z four / mass z (fun _ => False) = density (normal z hz) o univ four ∧
      ∀ ord : ∀ i, LinearOrder (Three i), ¬ increasing ord four := by
  rw [bridge z hz o, ← Hbox_eq]
  exact ⟨four_positive _ _,(four_equality _ _).2.1,four_unshifted⟩

end Ferrers.Restriction
