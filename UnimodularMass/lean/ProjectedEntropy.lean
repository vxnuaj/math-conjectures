import ProjectedEnergy
noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass.Discrete
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r}

theorem outputMass (A : Mat r n) (p : Fin n → Law) :
    mapLaw (joint p) A.mulVec = mass A p := by
  funext y
  rw [mapLaw,_root_.tsum_subtype,mass]
  apply tsum_congr
  intro x
  by_cases e : A *ᵥ x = y <;> simp [Set.indicator,e,joint]

/-- Entropy of the integral projection. No unimodularity assumption. -/
theorem projectedEntropy (hb : Central A p b) :
    entropy (mapLaw (joint p) A.mulVec) ≤ SupportBox.budget A p := by
  choose f finite means atoms vars using fun i => approximation (p i)
  let g (k : ℕ) (i : Fin n) := f i k
  let Y (k : ℕ) := mapLaw (joint (g k)) A.mulVec
  have h (k) : First (Y k) := (jointFirst (g k)).output A
  have bound (k) : ∃ v ≤ SupportBox.budget A (g k),
      HasSum (fun y => negMulLog (Y k y)) v := by
    obtain ⟨l,u,s⟩ := supportBox (p := g k) (fun i => finite i k)
    have H : Central A (g k) b := by
      unfold Central
      simp only [g,means]
      exact hb
    exact ⟨_,s.projectedEntropy H,(h k).entSum⟩
  have lim (y) : Tendsto (fun k => Y k y) atTop (𝓝 (mapLaw (joint p) A.mulVec y)) := by
    simp only [Y,outputMass]
    exact massLimit A p g atoms y
  have cost : Tendsto (fun k => SupportBox.budget A (g k)) atTop
      (𝓝 (SupportBox.budget A p)) :=
    (((detLimit A p g vars).log (detPositive A p).ne').add_const _).div_const _
  obtain ⟨v,le,s⟩ := seriesLimit (f := fun k y => negMulLog (Y k y))
    (g := fun y => negMulLog (mapLaw (joint p) A.mulVec y))
    (fun k y => negMulLog_nonneg ((h k).nn _) ((h k).le _)) bound
    (fun y => (continuous_negMulLog.tendsto _).comp (lim y)) cost
  exact s.tsum_eq.le.trans le

end Mass.Discrete
