import Ferrers.AllSlices

/-! Equality at a prescribed splitting axis. Positivity is required only
    for the original line product. The mixed-line test is confined to the
    chosen pair of lower slices, at the specified background. -/

noncomputable section
open Finset Function
namespace Ferrers.Restriction
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V)
  {s : Finset I} {P : Rel V} {i : I}

/-- A slice, union or intersection where the comparison is tight with positive product. -/
def tight (s : Finset I) (P : Rel V) :=
  minor w o s P = Hbox w o s P ∧ 0 < Hbox w o s P

/-- No line of the lower grid meets both exclusive parts of the pair. -/
def separated (s : Finset I) (i : I) (P : Rel V) (a b : V i) :=
  ∀ j ∈ s.erase i, ∀ x ∈ grid o ((s.erase i).erase j),
    ¬ Mixed (atLabel i a P) (atLabel i b P) j x

theorem separated_product {a b : V i} (h : separated o s i P a b) :
    Hbox w o (s.erase i) (step false i a b P) * Hbox w o (s.erase i) (step true i a b P) =
      Hbox w o (s.erase i) (atLabel i a P) * Hbox w o (s.erase i) (atLabel i b P) := by
  simp only [Hbox, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => prod_congr rfl fun x hx => ?_
  exact line_same w _ _ j x (h j hj x hx)

theorem tight_slice (hi : i ∈ s) (hp : 0 < Hbox w o s P)
    (eq : minor w o s P = Hbox w o s P) (a : V i) :
    tight w o (s.erase i) (atLabel i a P) := by
  have h := single_loss w o hi hp a
  have ha := (split_pos w o hi hp).1 a
  rw [eq, div_self hp.ne', one_le_div ha] at h
  exact ⟨le_antisymm (kernel_bound o _ w _) h,ha⟩

theorem tight_separated (hi : i ∈ s) (hp : 0 < Hbox w o s P)
    (eq : minor w o s P = Hbox w o s P) {a b : V i} (ne : a ≠ b) :
    separated o s i P a b := by
  rintro j hj x hx ⟨c,d,hc,hc',hd,hd'⟩
  have cd : c ≠ d := fun h => hd' (h ▸ hc)
  have pos := (w.bounds j cd).1
  have h := mixed_bound w o hi hp hj ne hx (w.odds j c d) pos.le
    ⟨c,d,hc,hc',hd,hd',le_rfl⟩
  rw [eq, div_self hp.ne'] at h
  exact (not_le.mpr (sub_lt_self _ (mul_pos (w.bounds i ne).1 pos))) h

theorem tight_pair (hi : i ∈ s) (hp : 0 < Hbox w o s P)
    (eq : minor w o s P = Hbox w o s P) {a b : V i} (ne : a ≠ b) (q : Bool) :
    tight w o (s.erase i) (step q i a b P) := by
  let D (k : Bool) := minor w o (s.erase i) (step k i a b P)
  let H (k : Bool) := Hbox w o (s.erase i) (step k i a b P)
  have hh := (split_pos w o hi hp).1
  have hs := separated_product w o (tight_separated w o hi hp eq ne)
  have hp' : 0 < H false * H true := hs.symm ▸ mul_pos (hh a) (hh b)
  have hu : 0 < H false := pos_of_mul_pos_left hp' (H_nn w o _ _)
  have ht : 0 < H true := pos_of_mul_pos_right hp' (H_nn w o _ _)
  have bound := (assembly w o hi hp).1 a b ne
  rw [eq, div_self hp.ne', ← hs] at bound
  have one : 1 ≤ D false * D true / (H false * H true) := by
    by_contra! h
    exact (not_le.mpr (sub_lt_self _ (mul_pos (w.bounds i ne).1 (sub_pos.mpr h)))) bound
  have le (k : Bool) : D k ≤ H k := kernel_bound o _ w _
  have nn (k : Bool) : 0 ≤ D k := D_nn w o _ _
  have both := ratio_pair (nn false) (nn true) hu ht (le false) (le true)
  have pos : 0 < H q := by cases q; exact hu; exact ht
  have small : 1 ≤ D q / H q := by
    cases q
    · exact one.trans both.1
    · exact one.trans both.2
  exact ⟨le_antisymm (le q) ((one_le_div pos).mp small),pos⟩

/-- The two pair tests are independent requirements, one for the union and
    one for the intersection. The statement includes a one-label split. -/
theorem split_iff (hi : i ∈ s) (hp : 0 < Hbox w o s P) :
    minor w o s P = Hbox w o s P ↔
      (∀ a : V i, tight w o (s.erase i) (atLabel i a P)) ∧
      (∀ a b : V i, a ≠ b →
        separated o s i P a b ∧ tight w o (s.erase i) (step false i a b P) ∧
          tight w o (s.erase i) (step true i a b P)) := by
  constructor
  · intro eq
    exact ⟨tight_slice w o hi hp eq, fun _ _ ne =>
      ⟨tight_separated w o hi hp eq ne, tight_pair w o hi hp eq ne false,
        tight_pair w o hi hp eq ne true⟩⟩
  rintro ⟨slices,pairs⟩
  apply (assembly w o hi hp).2 fun a => (slices a).1
  intro a b
  by_cases he : a = b
  · subst b
    rw [repeat_step, repeat_step, (slices a).1]
  obtain ⟨hsep,hu,ht⟩ := pairs a b he
  rw [hu.1, ht.1, separated_product w o hsep]

end Ferrers.Restriction
