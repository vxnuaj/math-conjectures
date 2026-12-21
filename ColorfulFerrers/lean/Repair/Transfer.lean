import Repair.Checker

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [DecidableEq I] {V W : I → Type}

def pull (f : ∀ i, W i → V i) (P : Rel V) : Rel W :=
  fun x => P (fun i => f i (x i))

theorem pull_step (f : ∀ i, W i → V i) (P : Rel V)
    (q : Bool) (j : I) (a b : W j) :
    step q j a b (pull f P) = pull f (step q j (f j a) (f j b) P) := by
  funext x
  have e (c : W j) : (fun i => f i (update x j c i)) =
      update (fun i => f i (x i)) j (f j c) := by
    funext i
    by_cases ij : i = j
    · subst i; simp
    simp [ij]
  simp only [step,pull,e]

/-- A coordinatewise pullback preserves the box test, including when labels coincide. -/
theorem ample_reindex {s : Finset I} {P : Rel V} (f : ∀ i, W i → V i)
    (h : Ample s P) : Ample (V := W) s (fun x => P (fun i => f i (x i))) := by
  change Ample s (pull f P)
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    refine ample_iff.mpr ⟨?_,?_⟩
    · intro i j hi hj ne a b c d
      simp only [pull_step]
      exact fun x => h.squares i j hi hj ne (f i a) (f i b) (f j c) (f j d) _
    intro q i a b hi
    rw [pull_step]
    exact ih _ (erase_ssubset hi) (h.reduce q i (f i a) (f i b) hi)

variable [Fintype I] [∀ i, Fintype (V i)]

/-- If a monotone extension fails on a given box, then two support labels
on the extended axis already witness a failure over the same lower box. -/
theorem failed_extend (P : Rel V) (i : I) (q : Dist (V i))
    (F : V i → (V i → Prop) → Prop) (hF : ∀ a, Monotone (F a))
    (hs : ∀ a (u v : V i → Prop), (∀ b, 0 < q.p b → (u b ↔ v b)) → (F a u ↔ F a v))
    (x y : Point V) (h : failed univ (extend i F P) x y) :
    ∃ c d, 0 < q.p c ∧ 0 < q.p d ∧ failed univ P (update x i c) (update y i d) := by
  by_contra! no
  have pos : ∃ c, 0 < q.p c := by
    by_contra! nh
    have hle := sum_nonpos (s := univ) (fun a _ => nh a)
    rw [q.total] at hle
    norm_num at hle
  obtain ⟨c,hc⟩ := pos
  let g : V i → V i := fun a => if 0 < q.p a then a else c
  have pg (a) : 0 < q.p (g a) := by
    unfold g; split <;> assumption
  let r : ∀ j, V j → V j := fun j a => if a = y j then y j else x j
  let f := update r i g
  have hA : Ample univ (V := V) (fun u => P (fun j => f j (u j))) := by
    apply on_map
    intro u v
    let l : ∀ j, Bits I j → Bits I j :=
      fun j b => if j = i then b else decide ((if b then v j else u j) = y j)
    have e (z : Point (Bits I)) :
        pick (fun j => f j (u j)) (fun j => f j (v j)) z =
          pick (update x i (g (u i))) (update y i (g (v i))) (fun j => l j (z j)) := by
      funext j
      by_cases ne : j = i
      · subst j; simp [pick,f,l]
      cases eq : z j <;> simp [pick,f,r,l,ne,eq]
    apply not_not.mpr
    simp_rw [e]
    have hA := not_not.mp (no (g (u i)) (g (v i)) (pg _) (pg _))
    exact ample_reindex l hA
  have hB := extend_ample i F hF hA
  have hC := ample_reindex (W := Bits I)
    (fun j b => if b then y j else x j) hB
  apply h
  have eq : (fun z : Point (Bits I) =>
      extend i F (V := V) (fun u => P (fun j => f j (u j))) (pick x y z)) =
      (fun z => extend i F P (pick x y z)) := by
    funext z
    apply propext
    apply hs
    intro b hb
    have e : (fun j => f j (update (pick x y z) i b j)) =
        update (pick x y z) i b := by
      funext j
      by_cases ne : j = i
      · subst j; simp [f,g,hb]
      cases hz : z j <;> simp [f,r,pick,ne,hz]
      intro e; exact e.symm
    exact Iff.of_eq (congrArg P e)
  rw [← eq]
  exact hC

variable (w : ∀ i, Dist (V i))

theorem risk_extend (P : Rel V) (i : I) (q : Dist (V i)) (m : ℕ)
    (hq : ∀ a, 0 < q.p a → 1 ≤ (m:ℝ) * q.p a)
    (F : V i → (V i → Prop) → Prop) (hF : ∀ a, Monotone (F a))
    (hs : ∀ a (u v : V i → Prop), (∀ b, 0 < q.p b → (u b ↔ v b)) → (F a u ↔ F a v)) :
    risk w (extend i F P) ≤ (m:ℝ)^2 * risk (update w i q) P := by
  rw [risk_replace,← Dist.mul,risk,times_mass]
  apply (tensor w).mono
  intro x
  rw [← Dist.mul]
  apply (tensor w).mono
  intro y
  split
  · rename_i h
    obtain ⟨c,d,hc,hd,bad⟩ := failed_extend P i q F hF hs x y h
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((q.times q).atom_le (x := (c,d)) bad) (sq_nonneg _))
    change 1 ≤ (m:ℝ)^2 * (q.p c * q.p d)
    calc
      _ ≤ ((m:ℝ) * q.p c) * ((m:ℝ) * q.p d) :=
        one_le_mul_of_one_le_of_one_le (hq c hc) (hq d hd)
      _ = _ := by ring
  exact mul_nonneg (sq_nonneg _) (Dist.mass_nn _ _)

end Ferrers.Stab
