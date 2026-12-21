import ScaledCovariance

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n m r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r} {a : Param n}
  (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) (hb : Central A p b)
include h

/-- A disintegration formula for every test of the total and the first partial sum. -/
theorem conditional (A : Mat r n) (b : Vec r) (m : ℕ) (a : Param n) (g : Vec n → Vec n → ℝ) :
    ∑ x ∈ pool A (m+m) l u b, g (total x) (total (fstHalf x)) * law h A b (m+m) a x =
      Bisection.totalMean (box h m) A (m • b) a
        (fun t => ∑ y ∈ splitSet (m • l) (m • u) t, g t y * Bisection.half (box h m) t y) := by
  rw [Bisection.distribution,← doublePart]
  have e := pairedLaw h A b m a (fun v => g (v.1+v.2) v.1)
  simp only [← totalBoth,← mul_div_assoc,← sum_div] at e
  exact e

include tu hb

theorem minimizerLaw (hm : 0 < m) (o : MinTilt h A b (m+m) a) :
    Feasible A p l u b (law h A b (m+m) a) ∧
    kl A p l u b (law h A b (m+m) a) = D A p l u b (2*m) ∧
    2 * D A p l u b m ≤
      D A p l u b (2*m) + Bisection.loss (box h m) A (m • b) a ∧
    Bisection.loss (box h m) A (m • b) a ≤ Bisection.entropy (box h m) A (m • b) a ∧
    Bisection.entropy (box h m) A (m • b) a ≤
      log ((2*π*exp 1) • (factor m • gram A (fun i => (p i).variance) +
        ((1:ℝ)/12) • (1 : Sq r))).det / 2 := by
  obtain ⟨d,md⟩ := existsTilt h tu hb m
  have pair := Bisection.chain (box h m) tu (center h m hb) (doubleMin o) d
  rw [two_mul, optimum tu hb o, optimum tu hb md]
  refine ⟨feasible tu hb o,value tu hb o,?_,pair.2,?_⟩
  · rw [doublePart]
    exact pair.1
  have nn (i : Fin n) : 0 ≤ factor m * (p i).variance :=
    mul_nonneg (factorPos hm).le (p i).vnn
  rw [← Bisection.scaled]
  exact Bisection.bound (box h m) tu (center h m hb) nn (momentBound tu hb hm o)

/-- The arbitrary-size bisection inequality. No invertibility of the covariance is assumed. -/
theorem split (hm : 0 < m) :
    2 * D A p l u b m ≤ D A p l u b (2*m) +
      log ((2*π*exp 1) • (((m:ℝ)^2/(2*m-1)) • gram A (fun i => (p i).variance) +
        ((1:ℝ)/12) • (1 : Sq r))).det / 2 := by
  obtain ⟨a,o⟩ := existsTilt h tu hb (m+m)
  obtain ⟨_,_,c,e,f⟩ := minimizerLaw h tu hb hm o
  exact c.trans (add_le_add_right (e.trans f) _)

end Mass.Replicas
