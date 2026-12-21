import Repair.Prune
import Repair.Closure
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

def distEdit (P Q : Rel V) : ℝ := (tensor w).mass (fun x => ¬(P x ↔ Q x))

theorem triangle (P Q R : Rel V) :
    distEdit w P R ≤ distEdit w P Q + distEdit w Q R :=
  (tensor w).mass_add fun _ _ => by tauto

/-- A change of law restricted to s can be compared at two stages. -/
def coupled (s : Finset I) (v u z : ∀ i, Dist (V i)) : Prop :=
  (∀ j ∈ s, u j = z j) ∧ (∀ j ∉ s, u j = w j ∧ z j = v j)

omit [Fintype I] in
theorem coupled_update (s : Finset I) (v u z : ∀ i, Dist (V i))
    (h : coupled w s v u z) (i : I) (q : Dist (V i)) :
    coupled w (insert i s) v (update u i q) (update z i q) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with e|a
    · subst j;simp
    by_cases e : j = i
    · subst j;simp
    simp only [update_of_ne e,h.1 j a]
  intro j hj
  have e : j ≠ i ∧ j ∉ s := by simpa using hj
  simp only [update_of_ne e.1]
  exact h.2 j e.2

/-- Each positive atom of the law on the sampled axes has mass ≥ 1/L. -/
def grain (s : Finset I) (L : ℝ) : Prop :=
  ∀ x : Point V, let p := ∏ i ∈ univ \ s, (w i).p (x i)
                 0 < p → 1 ≤ L * p

theorem grain_step {s : Finset I} {L : ℝ} (i : I) (hi : i ∉ s)
    (q : Dist (V i)) (m : ℕ) (hq : ∀ a, 0 < q.p a → 1 ≤ (m:ℝ)*q.p a)
    (h : grain w (insert i s) L) :
    grain (update w i q) s (L*m) := by
  intro x
  dsimp only
  have e : (univ \ s).erase i = univ \ (insert i s) := by
    ext j
    simp
  have g : (∏ j ∈ univ \ s, (update w i q j).p (x j)) =
      q.p (x i) * (∏ j ∈ univ \ (insert i s), (w j).p (x j)) := by
    rw [← mul_prod_erase _ _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩),update_self,e]
    congr 1
    exact prod_congr rfl fun j hj => by
      have ne : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl e))
      rw [update_of_ne ne]
  rw [g]
  intro hp
  have hl := pos_of_mul_pos_right hp (q.nn _)
  have hr := pos_of_mul_pos_left hp (prod_nonneg (fun _ _ => Dist.nn _ _))
  rw [mul_comm (q.p _),mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le (h x hl) (hq _ hr)

theorem grid_zero {L : ℝ} (hg : grain w ∅ L) (P : Rel V)
    (hb : L^2 * risk w P < 1) : risk w P = 0 := by
  refine le_antisymm ?_ (mass_nn _ _)
  rw [risk,Dist.mass,← Dist.const ((tensor w).times (tensor w)) 0]
  apply Dist.mono'
  rintro ⟨x,y⟩ h
  change 0 < (tensor w).p x * (tensor w).p y at h
  split
  · rename_i hf
    have sm := ((tensor w).times (tensor w)).atom_le
      (P := fun z => failed univ P z.1 z.2) (x := (x,y)) hf
    have g (z : Point V) (hz : 0 < (tensor w).p z) : 1 ≤ L * (tensor w).p z := by
      simpa only [sdiff_empty,tensor] using hg z (by simpa only [sdiff_empty,tensor] using hz)
    have hh := one_le_mul_of_one_le_of_one_le (g x (pos_of_mul_pos_left h ((tensor w).nn _)))
      (g y (pos_of_mul_pos_right h ((tensor w).nn _)))
    rw [mul_mul_mul_comm,← sq] at hh
    exact (hb.not_ge (hh.trans (mul_le_mul_of_nonneg_left sm (sq_nonneg L)))).elim
  simp

theorem ample_zero (hw : ∀ i a, 0 < (w i).p a) (P : Rel V)
    (h : risk w P ≤ 0) : Ample univ P := by
  apply of_boxes
  intro x y f
  have sm := ((tensor w).times (tensor w)).atom_le
    (P := fun z => failed univ P z.1 z.2) (x := (x,y)) f
  have g (z : Point V) : 0 < (tensor w).p z := prod_pos fun i _ => hw i _
  exact (mul_pos (g x) (g y)).not_ge (sm.trans h)
end Ferrers.Stab
