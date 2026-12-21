import WorstGrowth
import IntervalFibers

/- A direct statement of a strict violation of Leake–Mohammadi Yekta,
   arXiv:2609.39917v2, Question 1.6. The example is the shared-triples
   construction described in the surviving abstract attributed to Zixuan He.
   This file only translates the existing calculation to the source language. -/

noncomputable section
set_option autoImplicit false
open Matrix Finset Real Mass Mass.Triples
open scoped Matrix
namespace RefereeCheck
variable {r n : ℕ}

def feasible (M : Matrix (Fin r) (Fin n) ℤ) (a : Fin r → ℤ) : Set (Fin n → ℤ) :=
  {x | 0 ≤ x ∧ M *ᵥ x = a}

def count (M : Matrix (Fin r) (Fin n) ℤ) (a : Fin r → ℤ) : ℝ :=
  (Nat.card ↥(feasible M a) : ℝ)

def violation (r n : ℕ) : Prop :=
  ∃ (M : Matrix (Fin r) (Fin n) ℤ) (p : (Fin r → ℤ) → ℝ) (u : Fin r → ℤ) (g : ℝ),
    (M.map (Int.cast : ℤ → ℝ)).rank = r ∧
    (∀ f : Fin r → Fin n, Function.Injective f →
      (M.submatrix id f).det = -1 ∨ (M.submatrix id f).det = 0 ∨ (M.submatrix id f).det = 1) ∧
    M.IsTotallyUnimodular ∧
    (∀ y, (feasible M y).Finite) ∧
    (∀ y, 0 ≤ p y) ∧ HasSum p 1 ∧ (Function.support p).Finite ∧
    (∀ j, HasSum (fun y => p y * (y j : ℝ)) (u j : ℝ)) ∧
    (∀ y, 0 < p y → 0 < count M y) ∧ 0 < count M u ∧
    HasProd (fun y => count M y ^ (p y)) g ∧ count M u < g

theorem violationOfGap (s : ℕ) (hs : 0 < s) (gapPos : 0 < gapLog s) :
    violation (rows s) (Triples.width s) := by
  classical
  let Y : Fin 3 → Vec (rows s) := ![b s 0 1,b s 0 2,b s 3 3]
  let u : Fin 3 → ℝ := fun _ => 1/3
  have hu : OnSet univ u := ⟨by intros; unfold u; norm_num,fun _ e =>
    False.elim (e (mem_univ _)),by norm_num [u]⟩
  let T := univ.image Y
  let p := Info.push univ u Y
  have hp : OnSet T p := Info.pushLaw hu Y
  have counts (d t : ℤ) : count (A s) (b s d t) = (countAt s d t : ℝ) :=
    congrArg Nat.cast (sameCounts hs d t).1
  have hb : 0 < count (A s) (b s 1 2) := by
    rw [counts,centerCount hs]; positivity
  have pos (y) (h : y ∈ T) : 0 < count (A s) y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    fin_cases i <;> simp [Y,counts,leftCount hs,middleCount hs,rightCount hs]
  let g := ∏ y ∈ T, count (A s) y ^ (p y)
  refine ⟨A s,p,b s 1 2,g,(tripleRank s).trans (rowsEq s).symm,?_,binaryTU s,?_,
    hp.nn,?_,?_,?_,?_,hb,?_,?_⟩
  · intro f hf
    obtain ⟨v,hv⟩ := binaryTU s _ id f Function.injective_id hf
    rw [← hv]
    cases v <;> simp
  · have hn : 0 < Nat.card ↥(feasible (A s) (b s 1 2)) := by
      unfold count at hb
      exact_mod_cast hb
    obtain ⟨⟨x,hx⟩,fin⟩ := Nat.card_pos_iff.mp hn
    exact Counting.finiteAll (A := A s) (a := b s 1 2) (I := fun _ => Set.Ici 0)
      (fun _ => Set.ordConnected_Ici) (Set.finite_coe_iff.mp fin) ⟨x,hx⟩
  · exact hp.norm ▸ (hasSum_sum_of_ne_finset_zero hp.off : HasSum p (∑ y ∈ T, p y))
  · apply T.finite_toSet.subset
    intro y hy
    by_contra hn
    exact hy (hp.off y hn)
  · intro j
    have e := congrArg (fun z : Vec (rows s) => (z j : ℝ)) (affine s)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
    push_cast at e
    have mean : ∑ y ∈ T, p y * (y j : ℝ) = (b s 1 2 j : ℝ) := by
      rw [Info.expect _ _ Y (fun y => (y j : ℝ))]
      simp [Y,u,Fin.sum_univ_succ]
      linarith
    rw [← mean]
    exact hasSum_sum_of_ne_finset_zero (fun y hy => by simp [hp.off y hy])
  · intro y hy
    exact pos y (by by_contra h; exact hy.ne' (hp.off y h))
  · exact hasProd_prod_of_ne_finset_one (s := T) (fun y hy => by simp [hp.off y hy])
  have loss : log (count (A s) (b s 1 2)) < ∑ y ∈ T, p y * log (count (A s) y) := by
    rw [Info.expect _ _ Y (fun y => log (count (A s) y))]
    rw [← exactLoss hs] at gapPos
    simp only [Worst.logN,(sameCounts hs _ _).2] at gapPos
    simp [Y,u,Fin.sum_univ_succ,counts]
    linarith
  calc
    count (A s) (b s 1 2) = exp (log (count (A s) (b s 1 2))) := (exp_log hb).symm
    _ < exp (∑ y ∈ T, p y * log (count (A s) y)) := exp_lt_exp.mpr loss
    _ = g := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun y hy => by rw [rpow_def_of_pos (pos y hy),mul_comm]

theorem question16 : violation 169 227 := by
  have hr : rows 28 = 169 := (rowsEq 28).trans rfl
  have hn : Triples.width 28 = 227 := (widthEq 28).trans rfl
  rw [← hr,← hn]
  exact violationOfGap 28 (by decide) Worst.strict28

end RefereeCheck
