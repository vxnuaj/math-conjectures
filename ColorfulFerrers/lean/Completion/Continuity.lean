import Completion.Scale

/-! Finite minima suffice for continuity. The target set is fixed while
the weights vary. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
  (E : Finset (A × B))

abbrev Weights (A B : Type) := (A → ℝ) × (B → ℝ)

omit [Nonempty A] [Nonempty B] in
theorem checkMass_continuous :
    Continuous (fun z : Weights A B => checkMass z.1 z.2 E) := by
  unfold checkMass
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun d _ => ?_
  by_cases h : Fintype.equivFin B b < Fintype.equivFin B d
  · simp only [if_pos h]
    fun_prop
  simp only [if_neg h]
  exact continuous_const

include hx hy in
theorem density_continuous :
    ContinuousAt (fun z : Weights A B => checkDensity z.1 z.2 E) (x,y) := by
  apply (checkMass_continuous E).continuousAt.div
  · fun_prop
  exact (mul_pos (pow_pos (total_pos hx) 2) (pow_pos (total_pos hy) 2)).ne'

variable [DecidableEq A] [DecidableEq B]

include hx hy in
theorem distance_continuous :
    ContinuousAt (fun z : Weights A B => distance z.1 z.2 E) (x,y) := by
  let f (T : Finset (A × B)) (z : Weights A B) := cost z.1 z.2 E T
  have e : (fun z : Weights A B => distance z.1 z.2 E) =
      (targets A B).inf' targets_nonempty f := by funext z;rw [Finset.inf'_apply];rfl
  rw [e]
  refine ContinuousAt.finset_inf' _ fun T _ => ?_
  unfold f cost rawCost
  exact ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_pos (total_pos hx) (total_pos hy)).ne'

omit [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] in
theorem poly_continuous : Continuous (fun z : Weights A B => poly z.1 z.2 E) := by
  unfold poly
  refine continuous_finsetSum _ fun T _ => continuous_finsetProd _ fun v _ => ?_
  cases v <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

omit [Nonempty A] [Nonempty B] in
include hx hy in
theorem weighted_continuous (h : Live E) :
    ContinuousAt (fun z : Weights A B => weightedRatio z.1 z.2 E) (x,y) := by
  apply ContinuousAt.div
  · exact ContinuousAt.mul (by fun_prop) (poly_continuous E).continuousAt
  · unfold volume leftMass rightMass
    fun_prop
  exact ((volume_pos hx hy E).mpr h).ne'

omit [Fintype A] [Nonempty A] [DecidableEq A] in
include hx in
theorem grid_limit :
    Tendsto (fun t : ℝ => rescale t (natWeights (fun i => ⌈x i * t⌉₊))) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_nat_ceil_mul_div_atTop (hx i).le)

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] in
include hx hy in
theorem approximate (f g : Weights A B → ℝ)
    (hf : ContinuousAt f (x,y)) (hg : ContinuousAt g (x,y))
    (hint : ∀ (r : A → ℕ) (s : B → ℕ) (_ : ∀ a, 0 < r a) (_ : ∀ b, 0 < s b)
      (t : ℝ), 0 < t →
      f (rescale t (natWeights r),rescale t (natWeights s)) ≤
        g (rescale t (natWeights r),rescale t (natWeights s))) : f (x,y) ≤ g (x,y) := by
  have lim := (grid_limit hx).prodMk_nhds (grid_limit hy)
  refine le_of_tendsto_of_tendsto (hf.tendsto.comp lim) (hg.tendsto.comp lim) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact hint (fun i => ⌈x i*t⌉₊) (fun j => ⌈y j*t⌉₊)
    (fun i => Nat.ceil_pos.mpr (mul_pos (hx i) ht))
    (fun j => Nat.ceil_pos.mpr (mul_pos (hy j) ht)) t ht

include hx hy in
theorem weighted_edit :
    distance x y E ^ 3 ≤ 64 * checkDensity x y E := by
  refine approximate hx hy (fun z => distance z.1 z.2 E ^ 3) (fun z => 64 * checkDensity z.1 z.2 E)
    ((distance_continuous hx hy E).pow _) (continuousAt_const.mul (density_continuous hx hy E)) ?_
  intro r s hr hs t ht
  rw [scaled_distance ht,scaled_density ht]
  exact integral_edit r s E hr hs

include hx hy in
theorem weighted_deficit (h : Live E) :
    weightedRatio x y E ≤ Real.exp (-checkDensity x y E) := by
  refine approximate hx hy (fun z => weightedRatio z.1 z.2 E)
    (fun z => Real.exp (-checkDensity z.1 z.2 E)) (weighted_continuous hx hy E h)
    ((density_continuous hx hy E).neg.rexp) ?_
  intro r s hr hs t ht
  rw [scaled_ratio ht E (fun a => Nat.cast_pos.mpr (hr a)) (fun b => Nat.cast_pos.mpr (hs b)),
    scaled_density ht]
  exact integral_deficit r s E hr hs h

include hx hy in
theorem weighted_stability (h : Live E) :
    weightedRatio x y E ≤ Real.exp (-checkDensity x y E) ∧
    Real.exp (-checkDensity x y E) ≤ Real.exp (-(distance x y E ^ 3 / 64)) ∧
    (weightedRatio x y E = 1 ↔ NestedRows E) := by
  refine ⟨weighted_deficit hx hy E h,
    Real.exp_le_exp.mpr (neg_le_neg (by linarith only [weighted_edit hx hy E])),?_⟩
  rw [weightedRatio,div_eq_iff ((volume_pos hx hy _).mpr h).ne',one_mul,
    (graph_ferrers hx hy E).2,or_iff_right (not_not.mpr h)]

end Ferrers.Bipartite
