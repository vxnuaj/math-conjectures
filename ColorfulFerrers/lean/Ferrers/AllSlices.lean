import Ferrers.Restrict
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem mixed_bound (hi : i ∈ s) (hp : 0 < Hbox w o s P)
    {j : I} (hj : j ∈ s.erase i) {a b : V i} (ne : a ≠ b)
    {x : Point V} (hx : x ∈ grid o ((s.erase i).erase j))
    (g : ℝ) (hg : 0 ≤ g) (bad : Opposite w (atLabel i a P) (atLabel i b P) j x g) :
    minor w o s P / Hbox w o s P ≤ 1 - w.odds i a b * g := by
  have hh := (split_pos w o hi hp).1
  have lef := (assembly w o hi hp).1 a b ne
  refine lef.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (w.bounds i ne).1.le) _)
  rw [le_sub_comm,div_le_iff₀ (mul_pos (hh a) (hh b))]
  refine (mul_le_mul (kernel_bound o _ w _) (kernel_bound o _ w _) (D_nn w o _ _)
    (H_nn w o _ _)).trans ?_
  exact box_loss w o _ _ hj hx g hg bad

theorem box_glue (hp : 0 < Hbox w o s P) (sq : Squares s P)
    (eq : ∀ q i (a b : V i), i ∈ s →
      minor w o (s.erase i) (step q i a b P) = Hbox w o (s.erase i) (step q i a b P)) :
    minor w o s P = Hbox w o s P := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · let T := (grid o ∅).filter P
    have uniq (x : T) : x.val = o :=
      funext fun j => (on_grid o ∅ _).mp (mem_filter.mp x.property).1 j (by simp)
    have e : w.gram ∅ (fun x : T => x.val) = 1 := by
      ext x y
      have e : x = y := Subtype.ext ((uniq x).trans (uniq y).symm)
      subst y
      rw [one_apply_eq]
      simp [Law.gram]
    unfold minor Hbox
    rw [e, det_one, prod_empty]
  apply (assembly w o hi hp).2
  · intro a
    simpa only [repeat_step] using eq true i a a hi
  intro a b
  rw [eq _ _ _ _ hi,eq _ _ _ _ hi,box_same w o sq hi]

def Rates (g : I → ℝ) := ∀ i, 0 < g i ∧ g i ≤ 1 ∧ ∀ a b, a ≠ b → g i ≤ w.odds i a b

theorem all_slices (g : I → ℝ) (hg : Rates w g) :
    SliceLaws (minor w o) (Hbox w o) g where
  square := by
    intro s P sup hp sq
    obtain ⟨i,j,hi,hj,a,b,ne,x,hx,bad⟩ := mixed_witness o sup sq
    obtain ⟨c,d,u,v,r,t⟩ := bad
    have cd : c ≠ d := fun h => t (h ▸ u)
    refine (mixed_bound w o hi hp hj ne hx (g j) (hg j).1.le
      ⟨c,d,u,v,r,t,(hg j).2.2 _ _ cd⟩).trans ?_
    apply sub_le_sub_left
    rw [← prod_erase_mul s g hi,← prod_erase_mul (s.erase i) g hj,mul_comm _ (g i)]
    exact mul_le_mul ((hg i).2.2 _ _ ne)
      (mul_le_of_le_one_left (hg j).1.le (prod_le_one (fun k _ => (hg k).1.le)
        (fun k _ => (hg k).2.1)))
      (mul_nonneg (prod_nonneg fun k _ => (hg k).1.le) (hg j).1.le) (w.bounds i ne).1.le
  positive := fun _ _ _ hp sq q _ a b hi => box_pos w o hi hp sq q a b
  restrict := fun _ _ _ hp sq q i a b hi =>
    box_restrict w o hi hp sq q a b _ (hg i).2.1 ((hg i).2.2 a b)
  glue := fun _ _ _ hp sq eq => box_glue w o hp sq eq

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem rates_exist : ∃ g, Rates w g := by
  have e (i : I) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a b, a ≠ b → r ≤ w.odds i a b := by
    let t := univ.filter (fun z : V i × V i => z.1 ≠ z.2)
    by_cases h : t.Nonempty
    · obtain ⟨z,hz,hl⟩ := exists_min_image t (fun z => w.odds i z.1 z.2) h
      have hb := w.bounds i (mem_filter.mp hz).2
      exact ⟨_,hb.1,hb.2, fun a b ne => hl (a,b) (by simp [t,ne])⟩
    exact ⟨1,one_pos,le_rfl,fun a b ne => (h ⟨(a,b),by simp [t,ne]⟩).elim⟩
  exact Classical.axiomOfChoice e
end Ferrers
