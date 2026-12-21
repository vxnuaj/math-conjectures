import SegmentBox
import ThreePointLaw
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Segment
open Three Discrete
variable {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/3)

def pair (lo : 0 ≤ t) (hi : t ≤ 1/3) : Fin 2 → Law :=
  ![(rare lo hi).law,(bit (t := 1/2) (by norm_num) (by norm_num)).law]

theorem data :
    means (pair lo hi) = ![1,1/2] ∧
    ((pair lo hi) 0).variance = 2*t ∧ ((pair lo hi) 1).variance = 1/4 := by
  refine ⟨?_,?_,?_⟩
  · ext i
    fin_cases i <;> simp [means,pair,Three.mean,rare,bit]
  · simp [pair,Three.variance,rare]
    ring
  norm_num [pair,Three.variance,bit]

theorem central : Central A (pair lo hi) b := by
  change liftA A *ᵥ means (pair lo hi) = liftV b
  rw [(data lo hi).1]
  ext i
  fin_cases i
  norm_num [A,b,liftA,liftV,mulVec,dotProduct,Fin.sum_univ_two]

theorem ac (pos : 0 < t) : SupportBox (pair lo hi) 0 u := by
  constructor
  · intro i
    refine ⟨?_,fun k _ _ => ((pair lo hi) i).lc _⟩
    intro k lk ku
    fin_cases i
    · change 0 ≤ k at lk
      change k ≤ 2 at ku
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
        norm_num [pair,rare,Three.law,Three.atom] <;> linarith
    change 0 ≤ k at lk
    change k ≤ 1 at ku
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;>
      norm_num [pair,bit,Three.law,Three.atom]
  · intro i k h
    fin_cases i <;> simp [u] at h
    · exact (rare lo hi).off _ (by omega)
    simp [pair,bit,Three.law,Three.atom,show k ≠ 0 by omega,show k ≠ 1 by omega]

theorem det :
    (S A (pair lo hi)).det = 1+2*t+1/12 := by
  obtain ⟨_,a,c⟩ := data lo hi
  rw [Matrix.det_fin_one]
  norm_num [S,A,liftA,Matrix.mul_apply,Fin.sum_univ_two,a,c]
  ring

theorem probability (pos : 0 < t) : mass A (pair lo hi) b = t := by
  rw [(ac lo hi pos).event,count,fiberPair,sum_insert (by decide : left ∉ ({right} : Finset (Vec 2))),sum_singleton]
  norm_num [wt,Fin.prod_univ_two,pair,left,right,Three.law,Three.atom,rare,bit]
  ring

theorem obstruction : ¬∃ q : Vec 2 → ℝ, Prob q ∧
    (∀ x, A *ᵥ x ≠ b → q x = 0) ∧ convexOrder (joint (pair lo hi)) q := by
  rintro ⟨q,hq,f,c⟩
  have m : ((pair lo hi) 0).mean = 1 := congrFun (data lo hi).1 0
  obtain ⟨v,hv,s⟩ := c 0 _ (centeredSquare ((pair lo hi) 0).mean) _
    (jointSum (pair lo hi) 0 _ (Trunc.varianceSum _))
  have g : 1 ≤ v := by
    refine hasSum_le ?_ hq.norm s
    intro x
    by_cases e : A *ᵥ x = b
    · rw [m]
      exact le_mul_of_one_le_left (hq.nn _) (forced e)
    rw [f x e,mul_zero]
  rw [(data lo hi).2.1] at hv
  linarith

theorem failure (c : ℝ) (hc : 0 < c) :
    ∃ p : Fin 2 → Law, SupportBox p 0 u ∧ Central A p b ∧
      (S A p).det < 2 ∧ 0 < mass A p b ∧ √(S A p).det * mass A p b < c ∧
      ¬∃ q : Vec 2 → ℝ, Prob q ∧
        (∀ x, A *ᵥ x ≠ b → q x = 0) ∧ convexOrder (joint p) q := by
  let e := min (1/3) (c/3)
  have a : 0 < e := lt_min (by norm_num) (by positivity)
  have d : e ≤ 1/3 := min_le_left _ _
  have l : e ≤ c/3 := min_le_right _ _
  refine ⟨pair a.le d,ac a.le d a,central _ _,?_,?_,?_,obstruction _ _⟩
  · rw [det]; linarith
  · rwa [probability _ _ a]
  rw [probability _ _ a]
  have bnd : √(S A (pair a.le d)).det < 2 := by
    rw [det,sqrt_lt (by positivity) (by norm_num)]
    linarith
  linarith [mul_lt_mul_of_pos_right bnd a]

end Mass.Examples.Segment
