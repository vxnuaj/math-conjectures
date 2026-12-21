import Repair.Rectangles

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I H : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

/-- The error test with the label a held out of the support of q.
Repeated draws of a are allowed, in which case the test cannot fire. -/
def holdCost (P : Rel V) (i j : I) (t : ℝ) (q : Dist (V i)) (a : V i) :=
  (tensor w).avg fun x => (tensor w).mass fun y =>
    P (update x i a) ∧ t ≤ (w j).mass (fun b =>
      ¬ P (update (update y j b) i a) ∧ profile i q P x (update y j b))

theorem holdCost_nn (P : Rel V) (i j : I) (t : ℝ) (q : Dist (V i)) (a : V i) :
    0 ≤ holdCost w P i j t q a := (tensor w).nonneg fun _ => mass_nn _ _

variable [Fintype H]

def score (p : Prop) : ℝ := if p then 1 else 0

omit [Fintype I] in
theorem count_hold_fiber (P : Rel V) (i j : I) (t : ℝ) (ht : 0 < t)
    (u : H → V i) (q : H → Dist (V i)) (hs : ∀ h k, h ≠ k → 0 < (q h).p (u k))
    (l : H) (x y : Point V) :
    (∑ h, score (P (update x i (u h)) ∧ t ≤ (w j).mass (fun b =>
      ¬P (update (update y j b) i (u h)) ∧ profile i (q h) P x (update y j b)))) ≤
    2 + ((w j).times (w j)).mass (fun z =>
      ¬profile i (q l) P (update y j z.1) (update y j z.2) ∧
      ¬profile i (q l) P (update y j z.2) (update y j z.1)) / t^2 := by
  let C := fun (h : H) (b : V j) => P (update x i (u h)) ∧
    ¬P (update (update y j b) i (u h)) ∧ profile i (q h) P x (update y j b)
  have cross (h k : H) (ne : h ≠ k) (a b : V j) (ha : C h a) (hb : C k b) :
      P (update (update y j a) i (u k)) := ha.2.2 _ (hs h k ne) hb.1
  let U (h : H) := P (update x i (u h)) ∧ t ≤ (w j).mass (fun b =>
    ¬P (update (update y j b) i (u h)) ∧ profile i (q h) P x (update y j b))
  refine Rectangles.count (w j) C l _ ?_ ?_ ht U ?_
  · intro h k a ha hb
    by_contra ne
    exact hb.2.1 (cross h k ne a a ha hb)
  · intro h k hl kl ne a b ha hb
    exact ⟨fun f => hb.2.1 (f _ (hs l k kl.symm) (cross h k ne a b ha hb)),
      fun f => ha.2.1 (f _ (hs l h hl.symm) (cross k h ne.symm b a hb ha))⟩
  intro h hh
  exact hh.2.trans ((w j).mass_mono fun _ h' => ⟨hh.1,h'⟩)

/-- A single good omitted position controls the total heavy-fiber cost over
all choices of omitted position. Witnesses for different omitted labels are
disjoint and induce a checkerboard, unless one of the labels is omitted. -/
theorem holdCost_sum (P : Rel V) (i j : I) (t : ℝ) (ht : 0 < t)
    (u : H → V i) (q : H → Dist (V i)) (hs : ∀ h k, h ≠ k → 0 < (q h).p (u k))
    (l : H) (hc : incoherent w (profile i (q l) P) j ≤ t^2) :
    (∑ h, holdCost w P i j t (q h) (u h)) ≤ 3 := by
  unfold holdCost Dist.mass
  rw [Rectangles.exchange_sum]
  apply (tensor w).upper
  intro x
  rw [Rectangles.exchange_sum]
  apply ((tensor w).mono (count_hold_fiber w P i j t ht u q hs l x)).trans
  rw [Dist.add,Dist.const]
  simp_rw [div_eq_inv_mul,times_mass]
  rw [Dist.mul,← div_eq_inv_mul]
  change 2 + incoherent w (profile i (q l) P) j / t^2 ≤ 3
  linarith [(div_le_one (pow_pos ht 2)).mpr hc]

end Ferrers.Stab
