import Signed.Boxes
import Pivot.BoxThree

/-! Applying the quantitative witness estimate to a literal failed box. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed
open Stab

variable {I : Type} [DecidableEq I] {V : I → Type}

def mix (x y : Point V) (s : Finset I) (u : Vec I) (z : Point V) : Point V :=
  fun i => if i ∈ s then pick x y u i else z i

def pairQuant (x y : Point V) (q : Bool) (s : Finset I) : Op V :=
  fun P z => if q then ∀ u, P (mix x y s u z) else ∃ u, P (mix x y s u z)

theorem pair_quant_pick (x y : Point V) (q : Bool) (s : Finset I) :
    Pick x y q s (pairQuant x y q s) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : pairQuant x y q ∅ = id := by
      funext P z
      have h (u) : mix x y ∅ u z = z := by ext; simp [mix]
      cases q <;> simp [pairQuant,h]
    rw [he]
    exact .nil
  | @insert i s hi ih =>
    have he : pairQuant x y q (insert i s) =
        fun P => pairQuant x y q s (step q i (x i) (y i) P) := by
      funext P z
      have upd (u : Vec I) (b : Bool) :
          mix x y (insert i s) (update u i b) z =
            update (mix x y s u z) i (if b then y i else x i) := by
        funext k
        by_cases h : k = i
        · subst k
          simp [mix,pick]
        simp [mix,pick,h]
      have read (u : Vec I) :
          mix x y (insert i s) u z =
            update (mix x y s u z) i (if u i then y i else x i) := by
        simpa using upd u (u i)
      apply propext
      cases q <;> simp only [pairQuant,step,Bool.false_eq_true,↓reduceIte]
      · constructor
        · rintro ⟨u,hu⟩
          refine ⟨u,?_⟩
          rw [read] at hu
          split at hu <;> tauto
        · rintro ⟨u,hu | hu⟩
          · exact ⟨update u i false,by rw [upd]; exact hu⟩
          · exact ⟨update u i true,by rw [upd]; exact hu⟩
      · constructor
        · intro h u
          exact ⟨by simpa only [upd, Bool.false_eq_true,↓reduceIte] using h (update u i false),
            by simpa only [upd,↓reduceIte] using h (update u i true)⟩
        · intro h u
          rw [read]
          split; exacts [(h u).2,(h u).1]
    rw [he]
    exact ih.snoc i hi

variable [Fintype I]

/-- `Pass` quantifies over arbitrary backgrounds. Only the complementary
blocks are needed to detect failure in the indicated box. -/
theorem failed_not_pass (x y : Point V) (P : Rel V) :
    failed univ P x y → ¬Pass x y univ P := by
  intro hf hp
  apply hf
  rw [cube_iff]
  intro s hs
  have h := hp (pair_quant_pick x y true s) (pair_quant_pick x y false (univ \ s))
    (subset_univ _) (subset_univ _) (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) x
  have left (u v) :
      mix x y (univ \ s) v (mix x y s u x) = pick x y (joinBits s u v) := by
    funext i; by_cases hi : i ∈ s <;> simp [mix,pick,joinBits,hi]
  have right (u v) :
      mix x y s u (mix x y (univ \ s) v x) = pick x y (joinBits s u v) := by
    funext i; by_cases hi : i ∈ s <;> simp [mix,pick,joinBits,hi]
  simp only [pairQuant,Bool.false_eq_true,↓reduceIte,left,right] at h
  exact h hs

variable [∀ i, DecidableEq (V i)]

theorem box_test_not_iff (P : Rel V) :
    BoxTest (fun z => ¬P z) ↔ BoxTest P := by
  rw [box_test_iff,box_test_iff]
  refine ⟨fun h => ?_, Pivot.ample_not⟩
  simpa only [not_not] using Pivot.ample_not h

omit [DecidableEq I] in
theorem price_eq [∀ i, Fintype (V i)] (p : Law V) (x y : Point V) :
    price p x y univ = ∏ i ∈ free (box x y), p.odds i (x i) (y i) := by
  rw [price]
  refine (prod_subset (subset_univ (free (box x y))) ?_).symm.trans ?_
  · intro i _ hi
    rw [Law.corr,if_pos (not_not.mp ((mem_free x y i).not.mp hi))]
  · refine prod_congr rfl fun i hi => ?_
    rw [Law.corr,if_neg ((mem_free x y i).mp hi)]

end Ferrers.Signed
