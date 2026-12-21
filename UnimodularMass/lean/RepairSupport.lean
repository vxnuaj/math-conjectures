import RepairTheorem
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable {Ω : Type} {B : Finset Ω} {p : Ω → ℝ} {t : I → ℝ} {A Z : Ω → Board J I}
  {x y : Ω} {U V : Board J I}

theorem repair (nn : ∀ x ∈ B, 0 ≤ p x) (norm : ∑ x ∈ B, p x = 1)
    (hx : ∀ x ∈ B, p x ≠ 0 → A x ∈ Set.Icc 0 1) {d : J → ℝ}
    (fixed : ∀ x ∈ B, p x ≠ 0 → ∀ j, col (A x) j = d j) :
    ∃ Z ∈ Set.Icc (0 : Ω → Board J I) 1, (∀ x j, col (Z x) j = d j) ∧
    mean B p Z = mean B p A ∧ (∀ x i, row (Z x) i = goal B p A i) ∧
    cost B p A Z ≤ scale I * error B p (goal B p A) A := by
  classical
  let C := B.filter fun x => p x ≠ 0
  have eq (f : Ω → ℝ) : ∑ x ∈ B, p x*f x = ∑ x ∈ C, p x*f x := by
    exact (sum_subset (filter_subset _ _) fun x h n => by
      have e : p x = 0 := by by_contra hz; exact n (mem_filter.mpr ⟨h,hz⟩)
      rw [e,zero_mul]).symm
  have cn : ∑ x ∈ C, p x = 1 := by simpa [norm] using (eq (fun _ => 1)).symm
  have cp (x) (hc : x ∈ C) := (nn x (mem_filter.mp hc).1).lt_of_ne (mem_filter.mp hc).2.symm
  let D := fun x => if x ∈ C then A x else 0
  have hd (x) (hc : x ∈ C) : D x = A x := if_pos hc
  have box : D ∈ Set.Icc 0 1 := by
    have e (x) : D x ∈ Set.Icc 0 1 := by
      by_cases h : x ∈ C
      · rw [hd x h]; exact hx x (mem_filter.mp h).1 (mem_filter.mp h).2
      rw [show D x = 0 from if_neg h]
      exact ⟨le_rfl,fun _ _ => zero_le_one⟩
    exact ⟨fun x => (e x).1,fun x => (e x).2⟩
  have cd (x) (hc : x ∈ C) (j) : col (D x) j = d j := by
    rw [hd x hc]; exact fixed x (mem_filter.mp hc).1 (mem_filter.mp hc).2 j
  obtain ⟨W,hW,cw,m,r,b⟩ := correct cp cn box
    (fun x u y v j => (cd x u j).trans (cd y v j).symm)
  obtain ⟨o,ho⟩ := (show C.Nonempty from by
    by_contra! h
    simp [h] at cn)
  let Z := fun x => if x ∈ C then W x else W o
  have hz (x) (hc : x ∈ C) : Z x = W x := if_pos hc
  have all (x) : ∃ y ∈ C, Z x = W y := by
    by_cases hc : x ∈ C
    · exact ⟨x,hc,hz x hc⟩
    exact ⟨o,ho,if_neg hc⟩
  have ingrid (x) : Z x ∈ Set.Icc 0 1 := by
    obtain ⟨y,_,e⟩ := all x
    rw [e]
    exact ⟨hW.1 y,hW.2 y⟩
  have gt : goal B p A = goal C p D := by
    ext i
    rw [goal,goal,eq]
    exact sum_congr rfl fun x h => by rw [hd x h]
  refine ⟨Z,⟨fun x => (ingrid x).1,fun x => (ingrid x).2⟩,?_,?_,?_,?_⟩
  · intro x j
    obtain ⟨y,h,e⟩ := all x
    rw [e,cw y h,cd y h]
  · have g (V : Ω → Board J I) (F : Ω → Board J I)
        (e : ∀ x ∈ C, V x = F x) : mean B p V = mean C p F := by
      ext j i
      rw [mean,mean,eq]
      exact sum_congr rfl fun x h => by rw [e x h]
    rw [g Z W hz,m,g A D (fun x h => (hd x h).symm)]
  · intro x i
    obtain ⟨y,h,e⟩ := all x
    rw [e,r y h,gt]
  have costEq : cost B p A Z = cost C p D W := by
    rw [cost,cost,eq]
    exact sum_congr rfl fun x h => by rw [hd x h,hz x h]
  have lossEq : error B p (goal B p A) A = error C p (goal C p D) D := by
    rw [gt,error,error,eq]
    exact sum_congr rfl fun x h => by rw [hd x h]
  rwa [costEq,lossEq]
end Mass.Repair
