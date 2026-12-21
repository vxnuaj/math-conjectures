import Covering.CellDensity

/-! Compression to one letter per color. A star in a fiber erases its sum.
The map takes rows with distinctly colored free coordinates bijectively
to rows of the smaller cube. -/
open Finset
noncomputable section
namespace Cube.Compress

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {q d l : ℕ} [NeZero q] {f : I → J} {D : Finset I} {x : I → Fin q}
    {P Q : Cell I q}

def project (f : I → J) (P : Cell I q) : Cell J q :=
  fun j => if j ∈ (stars P).image f then none else
    some (∑ i with f i = j, read P i)

def vector (f : I → J) (x : I → Fin q) (j : J) :=
  ∑ i with f i = j, x i

omit [DecidableEq I] in
lemma proj_stars (f : I → J) (P : Cell I q) :
    stars (project f P) = (stars P).image f := by
  ext j
  rw [star,project]
  split <;> simp_all

lemma proj_row (hf : Set.InjOn f ↑D) (hp : P ∈ row D x l) :
    project f P ∈ row (D.image f) (vector f x) l := by
  rw [mem_row,proj_stars,card_image_of_injOn (hf.mono (stars_sub hp : stars P ⊆ D))]
  refine ⟨(mem_row.mp hp).1,?_⟩
  intro j hj
  rw [project,if_neg (fun he => hj (image_mono f (stars_sub hp) he))]
  apply congrArg some
  refine sum_congr rfl fun i hi => ?_
  have he : i ∉ D := fun h => hj (mem_image.mpr ⟨i,h,(mem_filter.mp hi).2⟩)
  simp [read,(mem_row.mp hp).2 i he]

omit [Fintype J] in
lemma proj_inj (hf : Set.InjOn f ↑D) : Set.InjOn (project (q := q) f) ↑(row D x l) := by
  intro P hp Q hq e
  have sp := stars_sub hp
  have sq := stars_sub hq
  have hs (i) (hi : i ∈ D) (P : Cell I q) (hp : stars P ⊆ D) :
      f i ∈ (stars P).image f ↔ i ∈ stars P := by
    exact ⟨fun h => by
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      rwa [← hf (hp hj) hi eq],mem_image_of_mem f⟩
  funext i
  by_cases hi : i ∈ D
  · have e' := congrFun e (f i)
    simp only [project,hs i hi P sp,hs i hi Q sq] at e'
    split at e'
    next h =>
      split at e'
      next k => rw [star.mp h,star.mp k]
      contradiction
    next h =>
      split at e'
      · contradiction
      next k =>
        have e'' := Option.some.inj e'
        let A := univ.filter fun j => f j = f i
        have ha : i ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
        have he : ∑ j ∈ A.erase i, read P j = ∑ j ∈ A.erase i, read Q j := by
          apply sum_congr rfl
          intro j hj
          obtain ⟨hne,hj⟩ := mem_erase.mp hj
          have hj' : j ∉ D := fun h => hne (hf h hi (mem_filter.mp hj).2)
          rw [read,read,(mem_row.mp hp).2 j hj',(mem_row.mp hq).2 j hj']
        rw [← add_sum_erase A (read P) ha,← add_sum_erase A (read Q) ha,he] at e''
        rw [← some_read h,← some_read k,add_right_cancel e'']
  rw [(mem_row.mp hp).2 i hi,(mem_row.mp hq).2 i hi]

theorem project_image (hf : Set.InjOn f ↑D) (x : I → Fin q) (l : ℕ) :
    (row D x l).image (project f) = row (D.image f) (vector f x) l := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hp => proj_row hf hp)
  rw [card_image_of_injOn (proj_inj hf),row_card,row_card,card_image_of_injOn hf]

end Cube.Compress
