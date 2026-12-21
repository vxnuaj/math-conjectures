import Covering.IdleChange
import Covering.IdleRows

/-! A label which retains the number of occurrences of every symbol
in each coset of the active span. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] [Fintype I] {q l d a : ℕ} [NeZero q]
    {D E : Finset I} {P Q A : Cell I q} {x y : I → Fin q}

def erase (a : ℕ) (b : Fin q) : Fin q := if b.val < q-a then 0 else b
def plain (a : ℕ) (P : Cell I q) : Cell I q := fun i => (P i).map (erase a)
def fixedSet (a : ℕ) (D : Finset I) (x : I → Fin q) := base D (erase a ∘ x)
def anchor (a : ℕ) (D : Finset I) (P : Cell I q) := ∀ i ∈ D, i ∉ bottom (plain a P)

omit [DecidableEq I] in
@[simp] lemma stars_plain (a : ℕ) (P : Cell I q) : stars (plain a P) = stars P := by
  ext i
  simp [plain]

lemma row_plain (a : ℕ) (hp : P ∈ row D x l) : plain a P ∈ row D (erase a ∘ x) l := by
  obtain ⟨hc,he⟩ := mem_row.mp hp
  exact mem_row.mpr ⟨by rwa [stars_plain],fun i hi => by simp [plain,he i hi]⟩

omit [DecidableEq I] in
lemma same_active (he : plain a P = plain a Q) {i : I} (hi : i ∈ live (plain a P)) :
    P i = Q i := by
  have h := congrFun he i
  have ha := active.mp hi
  simp only [plain] at h ha
  cases h1 : P i <;> cases h2 : Q i <;> simp [h1,h2,erase] at h ha ⊢
  split at h <;> split at h <;> grind

lemma anchor_base (h : anchor a D A) (ha : A ∈ row D x l) :
    bottom (plain a A) = fixedSet a D x := by
  rw [fixedSet,← base_eq (row_plain a ha)]
  exact (sdiff_eq_self_of_disjoint (disjoint_left.mpr fun i hi hd => h i hd hi)).symm

lemma along (h : anchor a D A) (ha : A ∈ row D x l) (hp : P ∈ row D x l) :
    plain a P ∈ cont D (plain a A) l := by
  have hd : dirs D (plain a A) = D :=
    sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ => h _)
  rw [cont,hd,mem_row]
  refine ⟨(mem_row.mp (row_plain a hp)).1,fun i hi => ?_⟩
  rw [(mem_row.mp (row_plain a hp)).2 i hi]
  simp [read,(mem_row.mp (row_plain a ha)).2 i hi]

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}

def bucket (v : I → V) (W : Finset V) (P : Cell I q) (b : Option (Fin q))
    (U : Finset V) := univ.filter fun i => P i = b ∧ cos W (v i) = U

abbrev LabelSet (I V : Type) [Fintype I] (q : ℕ) :=
  Label V q × (Option (Fin q) → Finset V → Fin (Fintype.card I+1))

def hist (a : ℕ) (v : I → V) (P : Cell I q) : LabelSet I V q :=
  (label v (plain a P),fun b U =>
    ⟨(bucket v (sums v (live (plain a P))) P b U).card,Nat.lt_succ_of_le (card_le_univ _)⟩)

omit [NeZero q] [DecidableEq I] [Binary V] in
lemma tick {b : Option (Fin q)} {U W : Finset V} {i : I} :
    i ∈ bucket v W P b U ↔ P i = b ∧ cos W (v i) = U := by simp [bucket]

omit [NeZero q] [Binary V] in
lemma outside (hp : P ∈ row D x l) (hq : Q ∈ row D x l)
    (v : I → V) (W : Finset V) (b : Option (Fin q)) (U : Finset V) :
    bucket v W P b U \ D = bucket v W Q b U \ D := by
  ext i
  by_cases hi : i ∈ D
  · simp [hi]
  simp [hi,tick,(mem_row.mp hp).2 i hi,(mem_row.mp hq).2 i hi]

end Cube.Rare
