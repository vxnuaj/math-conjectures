import MeanConvergence
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {P : ℕ → Fin n → Law} {q : Vec n → ℝ}

theorem vectorMeans (hq : First q)
    (lim : ∀ x, Tendsto (fun k => joint (P k) x) atTop (𝓝 (q x))) :
    Tendsto (fun k => means (P k)) atTop (𝓝 (avg q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let f (x : Vec n) := x i
  have h (a : ℤ) : Tendsto (fun k => (P k i).p a) atTop (𝓝 (mapLaw q f a)) := by
    have t := eventLimit q (fun k => joint (P k)) hq.nn (fun _ => nn _)
      hq.norm (fun _ => normalized _) lim (fun x => x i = a)
    have e : mapLaw q f a = ∑' x, if x i = a then q x else 0 := by
      rw [mapLaw,_root_.tsum_subtype]
      apply tsum_congr
      intro x
      by_cases d : x i = a <;> simp [Set.indicator,f,d]
    rw [e]
    exact t.congr fun k => (marginalAtom (P k) i a).tsum_eq
  have e : (∑' x : ℤ, (x:ℝ)*mapLaw q f x) = avg q i :=
    (hq.projectSum f (fun x => x) (hq.coord i).hasSum).tsum_eq
  rw [← e]
  exact convergeMean (P := fun k => P k i) (hq.project f) h

theorem preserveOutput (hq : First q) (cen : ∀ k, Central A (P k) b)
    (lim : ∀ x, Tendsto (fun k => joint (P k) x) atTop (𝓝 (q x))) :
    liftA A *ᵥ avg q = liftV b := by
  have cont : Continuous (fun z : Param n => liftA A *ᵥ z) :=
    (liftA A).mulVecLin.continuous_of_finiteDimensional
  exact tendsto_nhds_unique ((cont.tendsto _).comp (vectorMeans hq lim))
    (tendsto_const_nhds.congr fun k => (cen k).symm)
end Mass.Rays
