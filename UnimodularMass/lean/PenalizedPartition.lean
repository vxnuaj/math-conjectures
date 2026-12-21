import QuadraticTilt
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} [Fintype α] [Nonempty α] {μ : ℝ} {p : Fin m → α → ℝ}
  {X : Fin m → α → Param n} {g : Fin m → α → ℝ} {a : Param n}

def tiltLaw (X : Fin m → α → Param n) (g : Fin m → α → ℝ) (μ : ℝ) (a : Param n) :=
  fun j => tilted μ (X j) (g j) a

def pay (g : Fin m → α → ℝ) (D : (Fin m → α) → ℝ) (μ : ℝ) (y : Fin m → α) :=
  exp ((∑ j, g j (y j)) - μ * D y)

def loss (X : Fin m → α → Param n) (y : Fin m → α) := len (total X y)

theorem logProduct (X : Fin m → α → Param n) (g : Fin m → α → ℝ)
    (μ : ℝ) (a : Param n) (y : Fin m → α) :
    log (productLaw (tiltLaw X g μ a) y) = (∑ j, g j (y j)) - 2*μ*(a ⬝ᵥ total X y)
      - ∑ j, log (part μ (X j) (g j) a) := by
  have pos (j) : 0 < tiltLaw X g μ a j (y j) := div_pos (exp_pos _) (partPos _ _ _ _)
  rw [productLaw,log_prod (fun j _ => (pos j).ne')]
  simp only [tiltLaw,tilted,log_div (exp_pos _).ne' (partPos _ _ _ _).ne',factor,log_exp,
    sum_sub_distrib,← mul_sum,total,dotProduct_sum]

theorem completeSquare (X : Fin m → α → Param n) (g : Fin m → α → ℝ)
    (μ : ℝ) (a : Param n) (y : Fin m → α) :
    pay g (loss X) μ y = exp (free X g μ a - μ*len (total X y-a)) *
      productLaw (tiltLaw X g μ a) y := by
  have pos : 0 < productLaw (tiltLaw X g μ a) y := prod_pos fun j _ =>
    div_pos (exp_pos _) (partPos _ _ _ _)
  rw [pay,← exp_log pos,← exp_add,logProduct,free,loss]
  congr 1
  simp only [len,sub_dotProduct,dotProduct_sub,dotProduct_comm (total X y) a]
  ring

theorem tiltedMass (hn : 0 < n) (w : ∀ j, width (X j))
    (stat : ∑ j, mean (tiltLaw X g μ a j) (X j) = a) :
    exp (-(bonus n m)) ≤
      ∑ y : Fin m → α with len (total X y - a) ≤ radiusSq n, productLaw (tiltLaw X g μ a) y := by
  let Y := fun j => centered (tiltLaw X g μ a j) (X j)
  have eq (y : Fin m → α) : total Y y = total X y - a := by
    simp only [total,Y,centered,sum_sub_distrib,stat]
  simp_rw [← eq]
  exact smallBall hn fun j => draw (tiltedLaw _ _ _ _) (w j)

theorem lowerSum (hn : 0 < n) (hp : ∀ j, OnSet univ (p j)) (z : ∀ j, mean (p j) (X j) = 0)
    (w : ∀ j, width (X j)) (g : Fin m → α → ℝ) (h : 0 ≤ μ) :
    baseline p g - bonus n m - μ * radiusSq n ≤ log (∑ y, pay g (loss X) μ y) := by
  obtain ⟨a,stat⟩ := stationary hp z g h
  let T := univ.filter (fun y => len (total X y - a) ≤ radiusSq n)
  have pos : 0 < ∑ y, pay g (loss X) μ y := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [le_log_iff_exp_le pos]
  calc
    _ = exp (baseline p g - μ * radiusSq n) * exp (-(bonus n m)) := by
      rw [← exp_add]; congr 1; ring
    _ ≤ exp (baseline p g - μ * radiusSq n) * ∑ y ∈ T, productLaw (tiltLaw X g μ a) y :=
      mul_le_mul_of_nonneg_left (tiltedMass (g := g) (μ := μ) hn w stat) (exp_pos _).le
    _ ≤ ∑ y ∈ T, pay g (loss X) μ y := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      rw [completeSquare X g μ a]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j _ => (tiltedLaw _ _ _ _).nn _)
      exact exp_le_exp.mpr (sub_le_sub
        ((le_add_of_nonneg_left (mul_nonneg h (lenNN a))).trans (lower hp z g μ a))
        (mul_le_mul_of_nonneg_left (mem_filter.mp hy).2 h))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
end Mass.Bridge
