import MovingFiber
/-! The triple partition function is exactly a finite sum over the
original fiber, even if the common interval is infinite. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}
open Counting
variable {J : Fin n → Set ℤ} {d : Vec (width r n)} {w f g : Fin n → ℤ → ℝ}

def partition (A : Mat r n) (J : Fin n → Set ℤ) (w f g : Fin n → ℤ → ℝ)
    (d : Vec (width r n)) :=
  ∑ x ∈ allowed A J d, wt w x * wt f (x - low d) * wt g (high d - x)

theorem weights (w f g : Fin n → ℤ → ℝ) (x l u : Vec n) :
    wt (pack w f g) (lift x l u) = wt w x * wt f (x-l) * wt g (u-x) := by
  rw [wt,Fin.prod_univ_add,Fin.prod_univ_add (a := n) (b := n)]
  simp only [lift,pack,Fin.addCases_left,Fin.addCases_right,wt,mul_assoc]

theorem total (A : Mat r n) (J : Fin n → Set ℤ) (w f g : Fin n → ℤ → ℝ)
    (d : Vec (width r n)) :
    HasSum (Counting.term (matrix A) (intervals J) (pack w f g) d) (partition A J w f g d) := by
  classical
  let t := Counting.term (matrix A) (intervals J) (pack w f g) d
  let a := fun x => lift x (low d) (high d)
  have no (x) (hx : x ∉ Set.range a) : t x = 0 :=
    if_neg (fun h => hx ⟨val x,(projected h).2⟩)
  apply ((inject (low d) (high d)).hasSum_iff no).mp
  have e (x) (hx : x ∈ allowed A J d) :
      t (a x) = wt w x * wt f (x - low d) * wt g (high d - x) :=
    (if_pos (lifted hx)).trans (weights _ _ _ _ _ _)
  rw [partition,← sum_congr (rfl : allowed A J d = _) e]
  exact hasSum_sum_of_ne_finset_zero (fun _ hx => if_neg (fun h => hx (liftIff.mp h)))

theorem plain (A : Mat r n) (w : Fin n → ℤ → ℝ) (b : Vec r) (l u : Vec n)
    (wider : ∀ i, Set.Icc (l i) (u i) ⊆ J i) :
    partition A J w (fun _ _ => 1) (fun _ _ => 1) (pack b l u) = count A l u w b := by
  have e : allowed A J (pack b l u) = fiber A (Icc l u) b := by
    ext x
    rw [inAllowed,fiber,mem_filter,mem_Icc,lowPack,highPack,valPack]
    exact and_iff_left_of_imp fun h i => wider i ⟨h.1.1 i,h.1.2 i⟩
  simp [partition,count,e,wt]

end Mass.Moving
