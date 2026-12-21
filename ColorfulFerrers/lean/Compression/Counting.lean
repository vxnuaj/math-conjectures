import Compression.Shape
import Compression.Upper

/-! Count distinct errors on omitted slices and pass to the uniform product law. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression

variable {m n : ℕ}

def discrepancy (P Q : Rel (Shape m n)) : ℝ :=
  (((univ.filter (fun x => ¬(P x ↔ Q x))).card : ℕ) : ℝ) /
    (Fintype.card (Point (Shape m n)) : ℝ)

theorem label_card (m n : ℕ) : Fintype.card (Label m n) = n * n^m := by
  simp only [Label, Fintype.card_prod, Fintype.card_fin]

theorem tail_card (m n : ℕ) : Fintype.card (Tail m n) = ((4*m+2)*n)^(m+1) := by
  simp only [Tail, Side, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

theorem point_card (m n : ℕ) :
    Fintype.card (Point (Shape m n)) = (n * n^m) * ((4*m+2)*n)^(m+1) := by
  rw [← Fintype.card_congr (pack_equiv m n), Fintype.card_prod, label_card, tail_card]

/-- An injection on each omitted slice yields an injection on their disjoint union. -/
theorem error_injection (P Q : Rel (Shape m n)) (A : Finset (Label m n))
    (B : Finset ℕ) (h : ∀ a : Label m n, a ∉ A →
      ∃ f : (↥B) ↪ Tail m n, ∀ b, ¬(P (pack a (f b)) ↔ Q (pack a (f b)))) :
    Aᶜ.card * B.card ≤ (univ.filter (fun x => ¬(P x ↔ Q x))).card := by
  have hh (a : ↥(Aᶜ)) := h a.val (mem_compl.mp a.property)
  choose f hf using hh
  let E := univ.filter (fun x => ¬(P x ↔ Q x))
  let g : ↥(Aᶜ) × ↥B → ↥E := fun z =>
    ⟨pack z.1.val (f z.1 z.2), mem_filter.mpr ⟨mem_univ _, hf _ _⟩⟩
  have hg : Injective g := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ e
    have he : (a.val, f a b) = (a'.val, f a' b') :=
      (pack_equiv m n).injective (congrArg Subtype.val e)
    have ha : a = a' := Subtype.ext (congrArg Prod.fst he)
    subst a'
    have hb : b = b' := (f a).injective (congrArg Prod.snd he)
    rw [hb]
  simpa only [Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective g hg

/-- At least half the labels are omitted, each with the indicated number of errors. -/
theorem count_errors (hn : 0 < n) (P Q : Rel (Shape m n)) (A : Finset (Label m n))
    (ha : A.card ≤ n*n^m/2) (B : Finset ℕ)
    (h : ∀ a : Label m n, a ∉ A →
      ∃ f : (↥B) ↪ Tail m n, ∀ b, ¬(P (pack a (f b)) ↔ Q (pack a (f b)))) :
    (B.card:ℝ) / (2 * ((((4*m+2)*n:ℕ):ℝ)^(m+1))) ≤ discrepancy P Q := by
  have half : n * n^m ≤ 2 * Aᶜ.card := by
    rw [card_compl, label_card]
    omega
  have he := error_injection P Q A B h
  unfold discrepancy
  rw [point_card, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  calc
    _ = (n * n^m) * B.card * ((4*m+2)*n)^(m+1) := by ring
    _ ≤ (2 * Aᶜ.card) * B.card * ((4*m+2)*n)^(m+1) := by gcongr
    _ = (Aᶜ.card * B.card) * (2 * ((4*m+2)*n)^(m+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he

theorem shape_card_pos (m : ℕ) (hn : 0 < n) (i : Axis m) :
    0 < Fintype.card (Shape m n i) := by
  cases i
  · change 0 < Fintype.card (Label m n)
    rw [label_card]
    positivity
  · change 0 < Fintype.card (Side m n)
    rw [Fintype.card_fin]
    positivity

def uniform (m : ℕ) (hn : 0 < n) (i : Axis m) : Dist (Shape m n i) where
  p _ := (Fintype.card (Shape m n i) : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hp : (0:ℝ) < Fintype.card (Shape m n i) := by exact_mod_cast shape_card_pos m hn i
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

theorem discrepancy_eq_distEdit (hn : 0 < n) (P Q : Rel (Shape m n)) :
    discrepancy P Q = distEdit (uniform m hn) P Q := by
  have hp (x : Point (Shape m n)) :
      (Dist.tensor (uniform m hn)).p x = (Fintype.card (Point (Shape m n)):ℝ)⁻¹ := by
    simp only [Dist.tensor, uniform, Point, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  simp only [distEdit, Dist.mass, Dist.avg, hp, ← mul_sum, discrepancy,
    div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  convert (sum_boole (R := ℝ) (fun i => ¬(P i ↔ Q i)) univ).symm using 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

end Ferrers.Stab.Compression
