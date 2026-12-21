import Completion.SubgridMinor

/-! Lines meeting the box are indexed by the smaller grid. A fixed
    direction contributes one factor for each retained point. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type}
  (o : Point V) (s : Finset I) (L : ∀ i, Finset (V i)) (P : Rel V)
  [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : Law V)

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem inside_update (ho : inside L o) {i : I} {x : Point V} (hx : x i = o i)
    {a : V i} (ha : inside L (update x i a)) : inside L x := by
  intro j
  by_cases e : j = i
  · subst j
    rw [hx]
    exact ho i
  · have h := ha j
    rwa [update_of_ne e] at h

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem fixed_hit (hf : fixed o s L) {i : I} (hi : i ∉ s) {x : Point V} (hx : inside L x) :
    x i = o i := by
  have h := hx i
  rwa [hf i hi,mem_singleton] at h

omit [Fintype I] [∀ i, DecidableEq (V i)] in
theorem embedded_line (ho : inside L o) (i : s) (y : Point (SubLabel s L)) :
    lineMass (subLaw s L w) (P ∘ embed o s L) i y =
      lineMass w (retain L P) i.val (embed o s L y) := by
  unfold lineMass
  congr 1
  let f (a : V i.val) :=
    if retain L P (update (embed o s L y) i.val a) then w.p i.val a else 0
  refine Eq.trans ?_ (sum_subset (subset_univ (L i.val)) (f := f) ?_)
  · rw [← sum_coe_sort _ f]
    refine sum_congr rfl fun a _ => ?_
    simp only [f, Function.comp_apply, ← embed_update o s L y i a, retain,
      embed_inside o s L ho, true_and, subLaw]
  · intro a _ ha
    apply if_neg
    intro h
    have h' := h.1 i.val
    rw [update_self] at h'
    exact ha h'

theorem free_lines (ho : inside L o) (hf : fixed o s L) (i : s) :
    (∏ x ∈ grid o (univ.erase i.val), lineMass w (retain L P) i.val x) =
      ∏ y ∈ grid (base o s L ho) (univ.erase i), lineMass (subLaw s L w)
        (P ∘ embed o s L) i y := by
  symm
  let T := grid o (univ.erase i.val)
  refine Eq.trans ?_ (prod_subset (filter_subset (inside L) T) (f := lineMass w (retain L P) i.val)
    ?_)
  · refine prod_bij (fun y _ => embed o s L y) ?_ ?_ ?_ (fun y _ => embedded_line o s L P w ho i y)
    · intro y hy
      refine mem_filter.mpr ⟨?_, embed_inside o s L ho _⟩
      rw [axis_grid_iff] at hy
      unfold T
      rw [axis_grid_iff, embed_on, hy]
      rfl
    · exact fun _ _ _ _ h => embed_injective o s L h
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨y,rfl⟩ := embed_onto o s L hf h
      refine ⟨y,?_,rfl⟩
      rw [axis_grid_iff]
      apply Subtype.ext
      exact (embed_on o s L y i).symm.trans ((axis_grid_iff o _ _).mp hx)
  · intro x hx hn
    unfold lineMass
    rw [sub_eq_self]
    apply sum_eq_zero
    intro a _
    apply if_neg
    exact fun h => hn (mem_filter.mpr ⟨hx,inside_update o L ho ((axis_grid_iff o _ _).mp hx) h.1⟩)

theorem fixed_lines (hf : fixed o s L) {i : I} (hi : i ∉ s) :
    (∏ x ∈ grid o (univ.erase i), lineMass w (retain L P) i x) =
      (1 - w.p i (o i)) ^ (univ.filter (retain L P)).card := by
  let T := univ.filter (retain L P)
  have ht : T ⊆ grid o (univ.erase i) := by
    intro x hx
    exact (axis_grid_iff o x i).mpr (fixed_hit o s L hf hi (mem_filter.mp hx).2.1)
  have uniq (x : Point V) (a : V i) (h : retain L P (update x i a)) : a = o i := by
    simpa only [update_self] using fixed_hit o s L hf hi h.1
  have drop (x : Point V) (hx : x i = o i) : update x i (o i) = x := by
    rw [← hx,update_eq_self]
  rw [← prod_const]
  symm
  refine Eq.trans (prod_congr rfl ?_) (prod_subset ht ?_)
  · intro x hx
    have h := (mem_filter.mp hx).2
    have eq := drop x (fixed_hit o s L hf hi h.1)
    rw [lineMass, sum_eq_single_of_mem (o i) (mem_univ _), eq, if_pos h]
    exact fun a _ hn => if_neg fun ha => hn (uniq x a ha)
  · intro x hx hn
    rw [lineMass,sub_eq_self]
    refine sum_eq_zero fun a _ => if_neg ?_
    intro ha
    rw [uniq x a ha,drop x ((axis_grid_iff o x i).mp hx)] at ha
    exact hn (mem_filter.mpr ⟨mem_univ _, ha⟩)

theorem lines_scale (ho : inside L o) (hf : fixed o s L) :
    Hbox w o univ (retain L P) = factor o s L P w *
      Hbox (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) := by
  unfold Hbox
  rw [← prod_compl_mul_prod s]
  congr 1
  · rw [factor,fixedWeight,← prod_pow]
    exact prod_congr rfl fun i hi => fixed_lines o s L P w hf (mem_compl.mp hi)
  · rw [← prod_coe_sort s]
    exact prod_congr rfl fun i _ => free_lines o s L P w ho hf i

end Ferrers.Restriction
