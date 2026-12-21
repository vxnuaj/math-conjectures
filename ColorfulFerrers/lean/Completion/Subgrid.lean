import Ferrers.Delete

/-! Retaining arbitrary label sets, then identifying the smaller product
    with the corresponding box. The retained mass of each label is unchanged. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type}

/-- Points of the box and the predicate restricted to the original ambient grid. -/
def inside (L : ∀ i, Finset (V i)) (x : Point V) := ∀ i, x i ∈ L i

def retain (L : ∀ i, Finset (V i)) (P : Rel V) : Rel V := fun x => inside L x ∧ P x

/-- Outside `s` all axes have been fixed at the label from `o`. -/
def fixed (o : Point V) (s : Finset I) (L : ∀ i, Finset (V i)) :=
  ∀ i, i ∉ s → L i = {o i}

/-- Only retained axes and labels occur in this grid. -/
abbrev SubLabel (s : Finset I) (L : ∀ i, Finset (V i)) (i : s) : Type := ↥(L i.val)

variable (o : Point V) (s : Finset I) (L : ∀ i, Finset (V i))

def base (ho : inside L o) : Point (SubLabel s L) :=
  fun i => ⟨o i.val, ho i.val⟩

def embed (y : Point (SubLabel s L)) : Point V :=
  fun i => if hi : i ∈ s then (y ⟨i,hi⟩).val else o i

theorem embed_on (y : Point (SubLabel s L)) (i : s) :
    embed o s L y i.val = (y i).val := dif_pos i.property

theorem embed_off (y : Point (SubLabel s L)) {i : I} (hi : i ∉ s) :
    embed o s L y i = o i := dif_neg hi

theorem embed_inside (ho : inside L o) (y : Point (SubLabel s L)) :
    inside L (embed o s L y) := by
  intro i
  by_cases hi : i ∈ s
  · rw [embed, dif_pos hi]
    exact (y ⟨i,hi⟩).property
  · rw [embed_off o s L y hi]
    exact ho i

theorem embed_injective : Injective (embed o s L) := by
  intro u v h
  funext i
  apply Subtype.ext
  simpa only [embed_on] using congrFun h i.val

theorem embed_onto (hf : fixed o s L) {x : Point V} (h : inside L x) :
    ∃ y : Point (SubLabel s L), embed o s L y = x := by
  refine ⟨fun i => ⟨x i.val,h i.val⟩,?_⟩
  funext i
  by_cases hi : i ∈ s
  · rw [embed,dif_pos hi]
  · rw [embed_off o s L _ hi]
    have hx := h i
    rw [hf i hi, mem_singleton] at hx
    exact hx.symm

theorem embed_update (y : Point (SubLabel s L)) (i : s) (a : SubLabel s L i) :
    embed o s L (update y i a) = update (embed o s L y) i.val a.val := by
  funext j
  by_cases hj : j = i.val
  · subst j
    rw [embed_on,update_self,update_self]
  rw [update_of_ne hj]
  by_cases hj' : j ∈ s
  · have ne : (⟨j,hj'⟩ : s) ≠ i := fun h => hj (congrArg Subtype.val h)
    simp only [embed, dif_pos hj', update_of_ne ne]
  · rw [embed_off o s L _ hj',embed_off o s L _ hj']

variable [∀ i, Fintype (V i)] (w : Law V)

/-- Restriction without rescaling, even for an already subunit law. -/
def subLaw : Law (SubLabel s L) where
  p i a := w.p i.val a.val
  pos i a := w.pos _ _
  total i := by
    rw [sum_coe_sort (L i.val) (w.p i.val)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => (w.pos i.val a).le).trans
      (w.total i.val)

variable [Fintype I] [∀ i, DecidableEq (V i)]

theorem retain_bound {P : Rel V} (hp : 0 < Hbox w o univ P) :
    0 < Hbox w o univ (retain L P) ∧ minor w o univ P / Hbox w o univ P ≤
      minor w o univ (retain L P) / Hbox w o univ (retain L P) := by
  let Q : Finset I → Rel V := fun t x => (∀ i ∈ t, x i ∈ L i) ∧ P x
  have h (t : Finset I) : 0 < Hbox w o univ (Q t) ∧ minor w o univ P / Hbox w o univ P ≤
      minor w o univ (Q t) / Hbox w o univ (Q t) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [show Q ∅ = P by funext x; simp [Q]]
      exact ⟨hp, le_rfl⟩
    | @insert i t _ ih =>
      have e : Q (insert i t) = fun x => x i ∈ L i ∧ Q t x := by
        funext x
        simp [Q, and_assoc]
      rw [e]
      obtain ⟨hpos,hle⟩ := keep_labels w o (mem_univ i) ih.1 (L i)
      exact ⟨hpos, ih.2.trans hle⟩
  rw [show retain L P = Q univ by funext x; simp [Q,retain,inside]]
  exact h univ

theorem axis_grid_iff (x : Point V) (i : I) :
    x ∈ grid o (univ.erase i) ↔ x i = o i := by simp [on_grid]

theorem change_base (p : Point V) (P : Rel V) :
    minor w o univ P = minor w p univ P ∧ Hbox w o univ P = Hbox w p univ P := by
  constructor
  · change (cut (w.gram univ id) ((grid o univ).filter P)).det =
      (cut (w.gram univ id) ((grid p univ).filter P)).det
    rw [grid_full,grid_full]
  · refine prod_congr rfl fun i _ => ?_
    refine prod_nbij' (fun x => update x i (p i)) (fun x => update x i (o i)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      rw [axis_grid_iff,update_self]
    · intro x _
      rw [axis_grid_iff,update_self]
    · intro x hx
      rw [axis_grid_iff] at hx
      simp [← hx]
    · intro x hx
      rw [axis_grid_iff] at hx
      simp [← hx]
    · intro x _
      simp [lineMass]

end Ferrers.Restriction
