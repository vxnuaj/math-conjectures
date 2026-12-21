import InfiniteProduct
noncomputable section
open Finset Real Matrix
namespace Mass.Rays
open Discrete
variable {n : ℕ} {p : Vec n → ℝ} {I : Fin n → Set ℤ} {z : Param n}

def fixed (I : Fin n → Set ℤ) (z : Param n) : Set (Vec n → ℝ) :=
  {q | First q ∧ inBox q I ∧ avg q = z}

theorem hasAtom (hp : First p) : ∃ x, p x ≠ 0 := by
  by_contra! h
  have u := hp.norm.tsum_eq
  simp [h] at u

theorem strictAbove (hp : First p) (i : Fin n) {z : ℝ}
    (b : ∀ y, p y ≠ 0 → z ≤ (y i:ℝ)) {x : Vec n} (hx : p x ≠ 0) (lt : z < (x i:ℝ)) :
    z < avg p i := by
  have e (y) : z * p y ≤ (y i:ℝ) * p y := by
    by_cases h : p y = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (b _ h) (hp.nn _)
  have a := ((hp.norm.mul_left z).summable.tsum_lt_tsum e
    (mul_lt_mul_of_pos_right lt ((hp.nn _).lt_of_ne hx.symm)) (hp.coord i))
  rw [(hp.norm.mul_left z).tsum_eq,mul_one] at a
  exact a

theorem strictBelow (hp : First p) (i : Fin n) {z : ℝ}
    (b : ∀ y, p y ≠ 0 → (y i:ℝ) ≤ z) {x : Vec n} (hx : p x ≠ 0) (lt : (x i:ℝ) < z) :
    avg p i < z := by
  have e (y) : (y i:ℝ) * p y ≤ z * p y := by
    by_cases h : p y = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (b _ h) (hp.nn _)
  have a := (hp.coord i).tsum_lt_tsum e
    (mul_lt_mul_of_pos_right lt ((hp.nn _).lt_of_ne hx.symm)) (hp.norm.mul_left z).summable
  rw [(hp.norm.mul_left z).tsum_eq,mul_one] at a
  exact a

theorem avgBracket (hp : First p) (h : inBox p I) (i : Fin n) :
    bracket (I i) (avg p i) := by
  obtain ⟨x,hx⟩ := hasAtom hp
  have lo : ∃ l ∈ I i, (l:ℝ) ≤ avg p i := by
    by_contra! a
    exact lt_irrefl _ (strictAbove hp i (fun y hy => (a _ (h _ hy i)).le) hx (a _ (h _ hx i)))
  obtain ⟨l,hl,le⟩ := lo
  refine ⟨l,hl,?_⟩
  by_contra! a
  have t (y) (hy : p y ≠ 0) := a _ (h _ hy i) le
  exact lt_irrefl _ (strictBelow hp i (fun y hy => (t y hy).le) hx (t x hx))

variable {P : Fin n → Law} {a G : Param n}
def compatible (I : Fin n → Set ℤ) (z : Param n) (P : Fin n → Law) (a G : Param n) :=
  ∀ i, Fit (I i) (z i) (P i) (a i) (G i)

theorem givesLaw (h : compatible I z P a G) : joint P ∈ fixed I z := by
  refine ⟨jointFirst _,fun x nx i => (h i).off _ (prod_ne_zero_iff.mp nx i (mem_univ i)),?_⟩
  rw [jointAvg]
  exact funext fun i => (h i).mean

theorem givesAC (h : compatible I z P a G) (f : p ∈ fixed I z)
    (x) (nx : p x ≠ 0) : joint P x ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ bad => ?_
  have m := congrFun f.2.2 i
  rcases (h i).forced _ (f.2.1 _ nx i) bad with ⟨c,b⟩|⟨c,b⟩
  · exact (strictAbove f.1 i (fun y hy => b _ (f.2.1 _ hy i)) nx c).ne m.symm
  exact (strictBelow f.1 i (fun y hy => b _ (f.2.1 _ hy i)) nx c).ne m

theorem givesLog (h : compatible I z P a G) (x) (nx : joint P x ≠ 0) :
    log (joint P x) = (∑ i, a i * Trunc.x (P i) (x i)) - ∑ i, G i := by
  rw [joint,log_prod (prod_ne_zero_iff.mp nx),← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Trunc.x,(h i).mean,(h i).lin _ (prod_ne_zero_iff.mp nx i hi)]

end Mass.Rays
