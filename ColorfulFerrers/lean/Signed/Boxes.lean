import Repair.Transfer

/-!
# Literal binary boxes

We quantify over assignments on subsets of the free coordinates. A singleton
color in a box supplies no coordinate of either assignment. The correspondence
with the Boolean encoding handles all multiplicities in its fibers.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed
open Stab

variable {I : Type} [DecidableEq I] {V : I → Type} [∀ i, DecidableEq (V i)]

abbrev Box (V : I → Type) := ∀ i, Finset (V i)

def Binary (B : Box V) := ∀ i, 1 ≤ (B i).card ∧ (B i).card ≤ 2

def box (x y : Point V) : Box V := fun i => {x i, y i}

omit [DecidableEq I] in
theorem box_binary (x y : Point V) : Binary (box x y) := by
  intro i
  by_cases h : x i = y i <;> simp [box,h]

omit [DecidableEq I] in
theorem exists_endpoints (B : Box V) (h : Binary B) : ∃ x y, B = box x y := by
  have aux (i : I) : ∃ a b : V i, B i = {a,b} := by
    rcases eq_or_lt_of_le (h i).2 with hi | hi
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp hi
      exact ⟨a,b,he⟩
    · have hlo := (h i).1
      obtain ⟨a,ha⟩ := card_eq_one.mp (show (B i).card = 1 by omega)
      exact ⟨a,a,by simp [ha]⟩
  choose x y he using aux
  exact ⟨x,y,funext he⟩

variable [Fintype I]

def free (B : Box V) : Finset I := univ.filter fun i => (B i).card = 2

omit [DecidableEq I] in
theorem mem_free (x y : Point V) (i : I) : i ∈ free (box x y) ↔ x i ≠ y i := by
  by_cases h : x i = y i <;> simp [free,box,h]

abbrev Assignment (B : Box V) (A : Finset I) := (i : A) → ↥(B i.val)

/-- A point of the restricted family with the prescribed two assignments. -/
def Realizes (B : Box V) (P : Rel V) (A : Finset I)
    (u : Assignment B A) (v : Assignment B (free B \ A)) :=
  ∃ z : Point V, (∀ i, z i ∈ B i) ∧ P z ∧
    (∀ i : A, z i.val = (u i).val) ∧ (∀ i : ↥(free B \ A), z i.val = (v i).val)

def Shatters (B : Box V) (P : Rel V) (A : Finset I) :=
  ∀ u : Assignment B A, ∃ v : Assignment B (free B \ A), Realizes B P A u v

def StronglyShatters (B : Box V) (P : Rel V) (A : Finset I) :=
  ∃ v : Assignment B (free B \ A), ∀ u : Assignment B A, Realizes B P A u v

def BoxAmple (B : Box V) (P : Rel V) :=
  ∀ A ⊆ free B, Shatters B P A → StronglyShatters B P A

def BoxTest (P : Rel V) := ∀ B, Binary B → BoxAmple B P

def BoxTestOn (B : Box V) (P : Rel V) :=
  ∀ C, Binary C → (∀ i, C i ⊆ B i) → BoxAmple C P

variable (x y : Point V) (P : Rel V)

omit [DecidableEq I] [Fintype I] in
theorem pick_mem (u : Vec I) (i : I) : pick x y u i ∈ box x y i := by
  cases h : u i <;> simp [box,pick,h]

def assign (A : Finset I) (u : Vec I) : Assignment (box x y) A :=
  fun i => ⟨pick x y u i.val,pick_mem x y u _⟩

omit [Fintype I] in
theorem assign_surjective (A : Finset I) : Surjective (assign x y A) := by
  intro u
  let z : Vec I := fun i => if h : i ∈ A then decide ((u ⟨i,h⟩).val = y i) else false
  refine ⟨z,?_⟩
  funext i
  apply Subtype.ext
  change pick x y z i.val = (u i).val
  have hu := (u i).property
  simp only [box,mem_insert,mem_singleton] at hu
  simp only [pick,z,dif_pos i.property,decide_eq_true_eq]
  split <;> tauto

/-- An input bit on a fixed coordinate has no effect. -/
theorem realizes_iff (s : Finset I) (u v : Vec I) :
    let B := box x y
    let A := s ∩ free B
    Realizes B P A (assign x y A u) (assign x y (free B \ A) v) ↔
      P (pick x y (joinBits s u v)) := by
  intro B A
  constructor
  · rintro ⟨z,hz,hp,hu,hv⟩
    have he : z = pick x y (joinBits s u v) := by
      funext i
      by_cases hf : i ∈ free B
      · by_cases hs : i ∈ s
        · have h := hu ⟨i,mem_inter.mpr ⟨hs,hf⟩⟩
          change z i = pick x y u i at h
          simpa [pick,joinBits,hs] using h
        · have h := hv ⟨i,mem_sdiff.mpr ⟨hf,fun ha => hs (mem_inter.mp ha).1⟩⟩
          change z i = pick x y v i at h
          simpa [pick,joinBits,hs] using h
      · have hi : x i = y i := not_not.mp ((mem_free x y i).not.mp hf)
        simpa [B,box,hi,pick] using hz i
    exact he ▸ hp
  · intro hp
    refine ⟨_,pick_mem x y _,hp,?_,?_⟩
    · intro i
      change pick x y (joinBits s u v) i.val = pick x y u i.val
      simp only [pick,joinBits,if_pos (mem_inter.mp i.property).1]
    · intro i
      obtain ⟨hf,hn⟩ := mem_sdiff.mp i.property
      have hs : i.val ∉ s := fun h => hn (mem_inter.mpr ⟨h,hf⟩)
      change pick x y (joinBits s u v) i.val = pick x y v i.val
      simp only [pick,joinBits,if_neg hs]

theorem shatters_iff (s : Finset I) :
    Shatters (box x y) P (s ∩ free (box x y)) ↔ shattered s (fun b => P (pick x y b)) := by
  unfold Shatters shattered
  rw [(assign_surjective x y _).forall]
  apply forall_congr'
  intro u
  rw [(assign_surjective x y _).exists]
  exact exists_congr fun v => realizes_iff x y P s u v

theorem strongly_shatters_iff (s : Finset I) :
    StronglyShatters (box x y) P (s ∩ free (box x y)) ↔ strong s (fun b => P (pick x y b)) := by
  unfold StronglyShatters strong
  rw [(assign_surjective x y _).exists]
  apply exists_congr
  intro v
  rw [(assign_surjective x y _).forall]
  exact forall_congr' fun u => realizes_iff x y P s u v

theorem box_ample_iff : BoxAmple (box x y) P ↔ ¬failed univ P x y := by
  rw [failed,not_not,cube_iff]
  constructor
  · intro h s hs
    exact (strongly_shatters_iff x y P s).mp
      (h _ inter_subset_right ((shatters_iff x y P s).mpr hs))
  · intro h A hA
    have impl := h A
    rw [← shatters_iff,← strongly_shatters_iff,inter_eq_left.mpr hA] at impl
    exact impl

theorem box_test_iff : BoxTest P ↔ Ample univ P := by
  constructor
  · intro h
    exact of_boxes fun x y => (box_ample_iff x y P).mp (h _ (box_binary x y))
  · intro h B hb
    obtain ⟨x,y,rfl⟩ := exists_endpoints B hb
    exact (box_ample_iff x y P).mpr (not_not.mpr
      (ample_reindex (W := Bits I) (fun i b => if b then y i else x i) h))


theorem box_test_on_iff (B : Box V) (hB : Binary B) : BoxTestOn B P ↔ BoxAmple B P := by
  constructor
  · exact fun h => h B hB (fun _ => Subset.rfl)
  intro h C hC hsub
  obtain ⟨x,y,rfl⟩ := exists_endpoints B hB
  obtain ⟨u,v,rfl⟩ := exists_endpoints C hC
  rw [box_ample_iff,failed,not_not] at h ⊢
  let f : ∀ i, Bits I i → Bits I i := fun i b => decide ((if b then v i else u i) = y i)
  have he (a : Point (Bits I)) : pick x y (fun i => f i (a i)) = pick u v a := by
    funext i
    have hm := hsub i (pick_mem u v a i)
    simp only [box,mem_insert,mem_singleton] at hm
    change (if decide (pick u v a i = y i) then y i else x i) = _
    simp only [decide_eq_true_eq]
    split <;> tauto
  have ha := ample_reindex f h
  simpa only [he] using ha

theorem failed_iff : failed univ P x y ↔ ¬BoxTestOn (box x y) P := by
  rw [box_test_on_iff P _ (box_binary x y), box_ample_iff, not_not]

end Ferrers.Signed
