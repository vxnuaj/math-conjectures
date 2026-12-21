/- B15a, finite mixtures versus all real arc costs. See Cost.md. -/
import Msverify.EstablishedBounds.CostCounterexample
import Msverify.Question

namespace Msverify.EstablishedBounds

variable {A : Type*} [Fintype A]

def cost (c x : A → ℝ) : ℝ := ∑ a, c a * x a

theorem cost_linear (c : A → ℝ) : IsLinearMap ℝ (cost c) := by
  constructor
  · intro x y
    simp [cost,mul_add,Finset.sum_add_distrib]
  · intro r x
    simp [cost,Finset.mul_sum,mul_left_comm]

theorem functional_is_cost (L : (A → ℝ) →L[ℝ] ℝ) :
    ∃ c : A → ℝ, ∀ x, L x = cost c x := by
  classical
  refine ⟨fun a => L (Pi.single a 1), fun x => ?_⟩
  have he : ∑ a, x a • (Pi.single a (1 : ℝ) : A → ℝ) = x := by
    convert Finset.univ_sum_single x using 1
    apply Finset.sum_congr rfl
    intro a _
    ext b
    by_cases h : b = a <;> simp [h]
  calc
    L x = L (∑ a, x a • (Pi.single a (1 : ℝ) : A → ℝ)) := congrArg L he.symm
    _ = cost (fun a => L (Pi.single a 1)) x := by simp [map_sum,cost,mul_comm]

/-- Empty sets and repeated load vectors need no separate assumption. -/
theorem hull_iff_cost {Y : Set (A → ℝ)} (hY : Y.Finite) (x : A → ℝ) :
    x ∈ convexHull ℝ Y ↔ ∀ c, ∃ y ∈ Y, cost c y ≤ cost c x := by
  constructor
  · intro hx c
    by_contra! h
    have hs : Y ⊆ {y | cost c x < cost c y} := fun y hy => h y hy
    exact (lt_irrefl (cost c x))
      (convexHull_min hs (convex_halfSpace_gt (cost_linear c) (cost c x)) hx)
  · intro h
    by_contra hx
    obtain ⟨L,u,hx',hu⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ Y) (hY.isCompact_convexHull ℝ).isClosed hx
    obtain ⟨c,hc⟩ := functional_is_cost L
    obtain ⟨y,hy,hle⟩ := h c
    have ht := hx'.trans (hu y (subset_convexHull ℝ Y hy))
    rw [hc,hc] at ht
    exact ht.not_ge hle

/-- Specialize to a set of acceptable routings. No assumption on how
acceptability was defined, or that the cost-minimizing choice is unique. -/
theorem route_hull_iff_cost {R : Type*} [Finite R] (load : R → A → ℝ)
    (ok : R → Prop) (x : A → ℝ) :
    x ∈ convexHull ℝ (load '' {p | ok p}) ↔
      ∀ c, ∃ p, ok p ∧ cost c (load p) ≤ cost c x := by
  rw [hull_iff_cost ((Set.toFinite _).image load)]
  constructor
  · intro h c
    obtain ⟨y,⟨p,hp,rfl⟩,hle⟩ := h c
    exact ⟨p,hp,hle⟩
  · intro h c
    obtain ⟨p,hp,hle⟩ := h c
    exact ⟨load p,⟨p,hp,rfl⟩,hle⟩

theorem two_sided_hull_iff_cost {V J : Type*} [Fintype J] [DecidableEq A]
    (tail head : A → V) (s : V) (t : J → V) (d : J → ℝ) (x : A → ℝ) (D : ℝ) :
    let y := fun p : Routing tail head s t => routingLoad tail head d p
    x ∈ convexHull ℝ (y '' {p | ∀ a, x a - D ≤ y p a ∧ y p a ≤ x a + D}) ↔
      ∀ c, ∃ p, (∀ a, x a - D ≤ y p a ∧ y p a ≤ x a + D) ∧
        cost c (y p) ≤ cost c x := by
  classical
  exact route_hull_iff_cost _ _ _

/-- Regroup equal routes without requiring injectivity of the load map. -/
theorem route_hull_iff_weights {R : Type*} [Fintype R] (load : R → A → ℝ)
    (ok : R → Prop) (x : A → ℝ) :
    x ∈ convexHull ℝ (load '' {p | ok p}) ↔
      ∃ w : R → ℝ, (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧
        (∀ p, w p ≠ 0 → ok p) ∧ (∀ a, ∑ p, w p * load p a = x a) := by
  classical
  constructor
  · intro hx
    obtain ⟨ι,fi,w,z,hn,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose p hp hload using hz
    let W := fun q : R => ∑ i, if p i = q then w i else 0
    refine ⟨W,fun q => Finset.sum_nonneg (fun i _ => by split <;> simp [hn]),?_,?_,?_⟩
    · unfold W
      rw [Finset.sum_comm]
      simpa using hs
    · intro q h
      by_contra hbad
      apply h
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (show p i ≠ q by rintro rfl; exact hbad (hp i))
    · intro a
      have hcoord := congrFun he a
      rw [Finset.sum_apply] at hcoord
      unfold W
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm,← hcoord]
      apply Finset.sum_congr rfl
      intro i _
      simp [ite_mul,hload]
  · rintro ⟨w,hn,hs,hpos,hload⟩
    rw [route_hull_iff_cost]
    intro c
    by_contra! hbad
    have ht : ∃ p, 0 < w p := by
      by_contra! h
      have : ∑ p, w p ≤ 0 := Finset.sum_nonpos fun p _ => h p
      linarith
    obtain ⟨p,hp⟩ := ht
    have hlt : ∑ q, w q * cost c x < ∑ q, w q * cost c (load q) := by
      apply Finset.sum_lt_sum
      · intro q _
        by_cases h : w q = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (hbad q (hpos q h)).le (hn q)
      · exact ⟨p,Finset.mem_univ p,mul_lt_mul_of_pos_left (hbad p (hpos p hp.ne')) hp⟩
    rw [← Finset.sum_mul,hs,one_mul] at hlt
    have hc : ∑ q, w q * cost c (load q) = cost c x := by
      unfold cost
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← hload,Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
    exact hlt.ne hc.symm

end Msverify.EstablishedBounds
