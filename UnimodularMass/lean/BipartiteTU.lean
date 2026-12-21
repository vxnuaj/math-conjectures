import OpenTargets
noncomputable section
open Matrix Finset
open scoped Matrix
namespace Mass.Tables
variable {α β : Type} [DecidableEq α] {L R : β → α}

/-- Unsigned vertex-edge incidence with a specified bipartition. -/
def incid (L R : β → α) : Matrix α β ℤ :=
  Matrix.of fun i j => if i = L j ∨ i = R j then 1 else 0

theorem oneEndpoint {n : ℕ} {f : Fin (n+1) → α} (hf : Function.Injective f) (r : α) :
    ∃ i, ∀ l, l ≠ i → f l ≠ r := by
  by_cases h : ∃ i, f i = r
  · obtain ⟨i,rfl⟩ := h
    exact ⟨i,fun _ ne => hf.ne ne⟩
  push Not at h
  exact ⟨0,fun l _ => h l⟩

theorem bipartite (c : α → ℤ) (hc : ∀ i, c i ≠ 0)
    (hL : ∀ j, c (L j) = 1) (hR : ∀ j, c (R j) = -1) :
    (incid L R).IsTotallyUnimodular := by
  intro k f g hf hg
  induction k with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    let M := (incid L R).submatrix f g
    by_cases thin : ∃ j i, ∀ l, l ≠ i → M l j = 0
    · obtain ⟨j,i,e⟩ := thin
      change M.det ∈ _
      rw [det_succ_column M j,Fintype.sum_eq_single i (fun l h => by simp [e l h])]
      change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
      refine mul_mem (mul_mem ?_ ?_) ?_
      · exact pow_mem (show (-1:ℤ) ∈ MonoidHom.mrange SignType.castHom.toMonoidHom from
          ⟨-1,by simp⟩) _
      · change (if f i = L (g j) ∨ f i = R (g j) then (1:ℤ) else 0) ∈ _
        split
        · exact ⟨1,by simp⟩
        · exact ⟨0,by simp⟩
      · exact ih _ _ (hf.comp Fin.succAbove_right_injective)
          (hg.comp Fin.succAbove_right_injective)
    have a (j) : ∃ i, f i = L (g j) := by
      by_contra! h
      obtain ⟨i,s⟩ := oneEndpoint hf (R (g j))
      exact thin ⟨j,i,fun l hl => if_neg (not_or.mpr ⟨h l,s l hl⟩)⟩
    have b (j) : ∃ i, f i = R (g j) := by
      by_contra! h
      obtain ⟨i,s⟩ := oneEndpoint hf (L (g j))
      exact thin ⟨j,i,fun l hl => if_neg (not_or.mpr ⟨s l hl,h l⟩)⟩
    let x := c ∘ f
    have z : x ᵥ* M = 0 := by
      ext j
      obtain ⟨i,hi⟩ := a j
      obtain ⟨l,hl⟩ := b j
      have v : x i = 1 := by rw [show x i = c (f i) by rfl,hi,hL]
      have w : x l = -1 := by rw [show x l = c (f l) by rfl,hl,hR]
      have ne : i ≠ l := by rintro rfl; omega
      have entry (s) : M s j = (if s = i then 1 else 0) + (if s = l then 1 else 0) := by
        simp only [M,submatrix_apply,incid,of_apply,← hi,← hl,hf.eq_iff]
        by_cases e : s = i
        · simp [e,ne]
        simp [e]
      simp [vecMul,dotProduct,entry,mul_add,sum_add_distrib,v,w]
    have y := congrArg (fun t => t ᵥ* M.adjugate) z
    rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,zero_vecMul] at y
    have e : M.det * c (f 0) = 0 := congrFun y 0
    exact ⟨0,by rw [SignType.coe_zero]; exact ((mul_eq_zero.mp e).resolve_right (hc _)).symm⟩
end Mass.Tables
