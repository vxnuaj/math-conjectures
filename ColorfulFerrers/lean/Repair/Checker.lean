import Repair.Events
import Repair.Closure

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}

/-- Adding a second label to a coordinate of a failed test preserves failure. -/
theorem bad_duplicate (P : Rel V) (i : I) (a b : V i) (x y : Point V)
    (h : failed univ P (update x i a) (update y i a)) :
    failed univ P (update x i a) (update y i b) := by
  intro H
  have e (z : Point (Bits I)) :
      pick (update x i a) (update y i b) (update z i false) =
      pick (update x i a) (update y i a) z := by
    funext k
    by_cases ne : k = i
    · subst k; simp [pick]
    simp [pick,ne]
  apply h
  have hE := extend_ample (V := Bits I) i (fun _ u => u false) (fun _ _ _ le => le false) H
  change Ample univ (fun z : Point (Bits I) => P (pick (update x i a) (update y i b) (update z i false))) at hE
  simpa only [e] using hE

theorem cross_bad (P : Rel V) {i j : I} (ne : i ≠ j) (x y : Point V)
    (c d : V i) (hc : P (update x i c)) (hc' : ¬P (update (update x j (y j)) i c))
    (hd : P (update (update x j (y j)) i d)) (hd' : ¬P (update x i d)) :
    failed univ P (update x i c) (update y i d) := by
  intro H
  let z : Point (Bits I) := fun _ => false
  have e (r t : Bool) : pick (update x i c) (update y i d) (update (update z j t) i r) =
      update (update x j (if t then y j else x j)) i (if r then d else c) := by
    funext k
    by_cases ki : k = i
    · subst k; simp [pick]
    by_cases kj : k = j
    · subst k; simp [pick,ne.symm]
    simp [pick,z,ki,kj]
  apply unmixed H.squares (mem_univ i) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩) false true z
  refine ⟨false,true,?_⟩
  simp only [atLabel,e,Bool.false_eq_true,↓reduceIte,update_eq_self]
  exact ⟨hc,hd',hd,hc'⟩

open Dist
variable [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

theorem risk_replace (P : Rel V) (i : I) (q : Dist (V i)) :
    risk (update w i q) P =
    (tensor w).avg (fun x => (tensor w).avg (fun y =>
      (q.times q).mass (fun z => failed univ P (update x i z.1) (update y i z.2)))) := by
  simp only [risk,Dist.mass,times_avg,replace_axis]
  rw [q.swap (tensor w)]
  refine (tensor w).congr fun x => ?_
  simp_rw [q.swap (tensor w)]

theorem incoherent_pair (r : Point V → Point V → Prop) (j : I) :
    incoherent w r j =
    (tensor w).avg (fun x => (tensor w).mass (fun y =>
      ¬r x (update x j (y j)) ∧ ¬r (update x j (y j)) x)) := by
  unfold incoherent Dist.mass
  conv_rhs => rw [Dist.redraw w j]
  refine (tensor w).congr fun x => (w j).congr fun a => ?_
  rw [Dist.reset w j]
  simp only [update_self,update_idem,Dist.const]
  refine (w j).congr fun b => ?_
  split_ifs <;> rfl

theorem cross_risk (P : Rel V) (i : I) (q : Dist (V i)) (m : ℕ)
    (hq : ∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a) (j : I) :
    incoherent w (profile i q P) j ≤ (m:ℝ)^2 * risk (update w i q) P := by
  rw [incoherent_pair,risk_replace,← Dist.mul]
  apply (tensor w).mono
  intro x
  rw [← Dist.mul]
  apply (tensor w).mono
  intro y
  split
  · rename_i h
    by_cases ne : i = j
    · subst j
      exact (h.1 (fun c _ hc => by simpa only [update_idem] using hc)).elim
    simp only [profile] at h
    push Not at h
    obtain ⟨⟨c,hc,u,v⟩,⟨d,hd,u',v'⟩⟩ := h
    have bad := cross_bad P ne x y c d u v u' v'
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((q.times q).atom_le (x := (c,d)) bad) (sq_nonneg _))
    change 1 ≤ (m:ℝ)^2 * (q.p c * q.p d)
    calc
      _ ≤ ((m:ℝ) * q.p c) * ((m:ℝ) * q.p d) := one_le_mul_of_one_le_of_one_le
        (hq c hc) (hq d hd)
      _ = _ := by ring
  exact mul_nonneg (sq_nonneg _) (Dist.mass_nn _ _)


theorem split_risk (P : Rel V) (i : I) (q : Dist (V i)) :
    risk (update w i q) P = q.avg (fun a => q.avg (fun b =>
      ((tensor w).times (tensor w)).mass
        (fun z => failed univ P (update z.1 i a) (update z.2 i b)))) := by
  simp only [risk,Dist.mass,times_avg,replace_axis]
  refine q.congr fun a => ?_
  rw [(tensor w).swap q]

end Ferrers.Stab
