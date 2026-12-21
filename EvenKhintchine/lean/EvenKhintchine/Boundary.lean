import EvenKhintchine.Regions
import EvenKhintchine.EntropyFour

noncomputable section
namespace EK.Transition
open Finset
variable {m : ℕ}

def boundaryDefect (a : Fin (m+1) → ℝ) := (∑ i, (a i^2)^2) - 1/(m:ℝ)

theorem delete_zero {a : Fin (m+1) → ℝ} (hm : 0 < m)
    (ha : ∑ i, a i^2 = 1) (hz : ∃ i, a i = 0) :
    ∃ b : Fin m → ℝ, (∑ i, b i^2 = 1) ∧ moment a = moment b ∧ entropy a = entropy b ∧
      boundaryDefect a = defect b ∧ (IsFlat b → IsPad a) ∧ (IsPair b ↔ IsPair a) := by
  obtain ⟨j,hj⟩ := hz
  let e := Equiv.swap j 0
  let b := fun i : Fin m => a (e i.succ)
  have he : a ∘ e = Fin.cons (0:ℝ) b := by
    funext i
    cases i using Fin.cases <;> simp [e,b,hj]
  have hs (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (a i) = ∑ i, f (b i) := by
    rw [← Equiv.sum_comp e (fun i => f (a i))]
    change ∑ i, f ((a ∘ e) i) = _
    rw [he]; simp [Fin.sum_univ_succ,hf]
  have hb : ∑ i, b i^2 = 1 := (hs (fun x => x^2) (by norm_num)).symm.trans ha
  have h : moment a = moment b := by
    funext p
    rw [← moment_perm e, he, moment_zero_cons]
  have hd := deriv_moment a
  rw [h] at hd
  refine ⟨b,hb,h,hd.unique (deriv_moment _),?_,?_,?_,fun h i => h (e i.succ)⟩
  · rw [boundaryDefect,defect_as_sum hm b hb,hs (fun x => (x^2)^2) (by norm_num)]
  · intro hf
    refine ⟨j,?_⟩
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    have h0 : e i = j ↔ i = 0 := by rw [← Equiv.eq_symm_apply]; simp [e]
    unfold pad
    simp only [h0]
    cases i using Fin.cases
    · simp [e,hj]
    · rename_i i;simpa [b] using hf i
  · intro hf i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i using Fin.cases
    · simp [e,hj]
    · exact hf _

theorem boundary_five_log (a : Fin 5 → ℝ) (ha : ∑ i, a i^2 = 1) (hz : ∃ i, a i = 0) :
    entropy a ≤ entropy (flat 4) ∧ (entropy a = entropy (flat 4) ↔ IsPad a ∨ IsPair a) := by
  obtain ⟨b,hb,_,he,_,hf,hp⟩ := delete_zero (m:=4) (by decide) ha hz
  have hl := endpoint (hb.trans (flat_unit (n:=4) (by decide)).symm) 0
    (fun p ha' hb' => by simpa using (sharp_four p ha' (by linarith) b hb).1)
  refine ⟨by simpa [he] using hl,fun h => ((logarithmic_four_eq b hb).mp
    (he.symm.trans h)).imp hf hp.mp,?_⟩
  rintro (h|h)
  · have hd := deriv_moment a
    rw [show moment a = moment (flat 4) by funext p;exact padded_eq h p] at hd
    exact hd.unique (deriv_moment _)
  · rw [he,logarithmic_four_eq b hb]
    exact Or.inr (hp.mpr h)
end EK.Transition
