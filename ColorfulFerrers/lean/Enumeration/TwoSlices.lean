import Enumeration.Pair
import Ferrers.Assembly

/-!
# Two slices on an active grid
-/

open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V)
  {s : Finset I} {P : Rel V} {i : I}

theorem no_points_H (h : (grid o s).filter P = ∅) : Hbox w o s P = 1 := by
  unfold Hbox
  refine prod_eq_one fun j hj => prod_eq_one fun x hx => ?_
  have he (a : V j) : ¬ P (update x j a) := by
    have mem := up_grid o (s.erase j) j hx a
    rw [insert_erase hj] at mem
    intro had
    have bad := mem_filter.mpr ⟨mem,had⟩
    rw [h] at bad
    exact notMem_empty _ bad
  simp [lineMass, he]

/-- Lemma 5.1. The same cross matrix gives the volume quotient, the exact
ratio and its chord bound. Empty extra slices may carry positive mass. -/
theorem two_slices (hi : i ∈ s) (hp : 0 < Hbox w o s P) {a b : V i} (ne : a ≠ b)
    (hs : ∀ x ∈ grid o s, P x → x i = a ∨ x i = b)
    (hd : 0 < minor w o (s.erase i) (atLabel i a P) *
      minor w o (s.erase i) (atLabel i b P)) :
    let A := pieces o (s.erase i) i P a
    let B := pieces o (s.erase i) i P b
    let D := fun c => minor w o (s.erase i) (atLabel i c P)
    let H := fun c => Hbox w o (s.erase i) (atLabel i c P)
    let U := minor w o (s.erase i) (step false i a b P)
    let L := minor w o (s.erase i) (step true i a b P)
    let r := D a / H a * (D b / H b)
    let t := w.odds i a b
    let R := minor w o s P / Hbox w o s P
    0 < t ∧ t ≤ 1 ∧
      ∃ W : Matrix (Point V) (Point V) ℝ, Wᴴ * W = w.gram (s.erase i) id ∧
      ∃ (ha : Free W A) (hb : Free W B),
        let C := cross W A B ha hb
        (∀ j, 0 ≤ singular C j ∧ singular C j ≤ 1) ∧
        U*L / (D a * D b) = ∏ j, (1 - singular C j ^ 2) ∧
        R = r * ∏ j, (1 - t * singular C j ^ 2) ∧
        R ≤ (1-t) * r + t * (U*L / (H a * H b)) := by
  let dec : DecidableEq (V i) := inferInstance
  let lo := LinearOrder.lift' (Fintype.equivFin (V i)) (Fintype.equivFin _).injective
  letI ord : LinearOrder (V i) := { lo with
    toDecidableEq := dec
    compare_eq_compareOfLessAndEq := by
      intro x y
      have h := @LinearOrder.compare_eq_compareOfLessAndEq _ lo x y
      convert h using 2 }
  let u := s.erase i
  have hn : i ∉ u := notMem_erase _ _
  let D := fun c => minor w o u (atLabel i c P)
  let H := fun c => Hbox w o u (atLabel i c P)
  let S := pieces o u i P
  let G := w.gram u id
  have zero (c) (ca : c ≠ a) (cb : c ≠ b) : S c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    have mem := up_grid o u i gx c
    rw [show insert i u = s from insert_erase hi] at mem
    have bad := hs _ mem px
    simp [ca, cb] at bad
  have ed : minor w o s P = (stack (w.p i) S G).det := by
    let e := glueEquiv o u i hn P
    let sub := fun x : ((grid o (insert i u)).filter P) => x.val
    have eq : stack (w.p i) S G = (w.gram (insert i u) sub).submatrix e e := by
      ext ⟨c,x⟩ ⟨d,y⟩
      exact (kernel_insert u i w hn x.val y.val c d).symm
    rw [eq, det_submatrix_equiv_self]
    change minor w o s P = minor w o (insert i u) P
    rw [show insert i u = s from insert_erase hi]
  have eh : Hbox w o s P = H a * H b * vert S (w.p i) := by
    have ph : (∏ c, H c) = H a * H b :=
      prod_support H ne fun c ca cb => no_points_H w o (zero c ca cb)
    conv_lhs => rw [← insert_erase hi,H_split o _ _ w hn]
    rw [← ph]
    rfl
  obtain ⟨W,hw⟩ := gram_root G (w.gram_psd u id)
  have wd (c) : vol W (S c) = D c := by rw [vol,hw]; rfl
  have fr (c) (h : D c ≠ 0) : Free W (S c) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    change vol W (S c) ≠ 0
    rw [wd]; exact h
  have ha := fr a (left_ne_zero_of_mul hd.ne')
  have hb := fr b (right_ne_zero_of_mul hd.ne')
  have ec (Q : Rel V) : minor w o u Q = (cut G ((grid o u).filter Q)).det := rfl
  have eu : minor w o u (step false i a b P) = vol W (S a ∪ S b) := by
    rw [ec, (filter_step o u i P a b).1, vol, hw]
  have ei : minor w o u (step true i a b P) = vol W (S a ∩ S b) := by
    rw [ec, (filter_step o u i P a b).2, vol, hw]
  obtain ⟨hh,hl⟩ := split_pos w o hi hp
  obtain ⟨lt,le⟩ := w.bounds i ne
  have pq := w.pair_sum i ne
  have pa := w.pos i a
  have pb := w.pos i b
  have et : w.odds i a b * ((1-w.p i a)*(1-w.p i b)) = w.p i a * w.p i b :=
    div_mul_cancel₀ _ (mul_pos (show 0 < 1-w.p i a by linarith)
      (show 0 < 1-w.p i b by linarith)).ne'
  have pr := pair_ratio W S ne zero ha hb (w.p i) (fun j => (w.pos i j).le)
    (vert_pos S _ hl) _ et lt.le le (H a) (H b) (hh a) (hh b)
  have e := (cross_identity W _ _ ha hb).1.trans (cross_identity W _ _ ha hb).2
  refine ⟨lt, le, W, hw, ha, hb, (cross_excess W _ _ ha hb).1, ?_⟩
  dsimp only
  rw [wd, wd] at e
  dsimp only at pr
  rw [hw, wd, wd] at pr
  rw [ed, eh]
  unfold u at eu ei
  rw [eu, ei]
  exact ⟨e, pr⟩

end Ferrers.Enumeration
