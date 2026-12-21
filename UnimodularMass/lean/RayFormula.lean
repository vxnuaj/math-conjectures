import UniquePeak
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}
    {z : Param n} {P : Fin n → Law}

theorem anyOptimum (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty)
    (hz : z ∈ realFiber A I b) (mz : IsMaxOn (value I) (realFiber A I b) z)
    (hp : joint P ∈ fixed I z) (mx : IsMaxOn entropy (fixed I z) (joint P)) :
    (∀ x ∈ points A I b, joint P x = exp (-value I z)) ∧
    1 / (√constant)^r * (exp (value I z) / √(S A P).det) ≤ ((points A I b).ncard:ℝ) ∧
    ((points A I b).ncard:ℝ) ≤ 2^r * (exp (value I z) / √(S A P).det) := by
  obtain ⟨v,hv,mv,flat⟩ := existence tu box fin ne
  obtain ⟨h,m⟩ := maximizeProjected box hz mz hp mx
  have eq := jointInjective (uniqueMax hv h mv m)
  subst v
  have c : Central A P b := by
    have t := h.2.2
    rw [jointAvg] at t
    exact t
  rw [maximumValue hp mx,Set.ncard_eq_toFinset_card _ fin]
  exact ⟨flat,flatCount tu c (fun _ hx => (fin.mem_toFinset.mp hx).2)
    (fun x hx nx => fin.mem_toFinset.mpr ⟨hp.2.1 _ nx,hx⟩) _
    (fun _ hx => flat _ (fin.mem_toFinset.mp hx))⟩

theorem uniqueMean (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    ∃! z, z ∈ realFiber A I b ∧ IsMaxOn (value I) (realFiber A I b) z := by
  obtain ⟨P,h,m,_⟩ := existence tu box fin ne
  obtain ⟨hz,mz,_⟩ := maximizeMeans box h m
  refine ⟨_,⟨hz,mz⟩,?_⟩
  rintro y ⟨hy,my⟩
  obtain ⟨Q,_,_,_,d,f,_⟩ := productMaximum box hy.1
  obtain ⟨hq,mq⟩ := maximizeProjected box hy my d f
  exact d.2.2.symm.trans (congrArg avg (uniqueMax hq h mq m))

/-- Optimized determinant formula for a finite central fiber in a possibly
unbounded box. Both existence and the assertion for every optimizer are explicit. -/
theorem optimum (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    (∃! z, z ∈ realFiber A I b ∧ IsMaxOn (value I) (realFiber A I b) z) ∧
    ∀ z ∈ realFiber A I b, IsMaxOn (value I) (realFiber A I b) z →
    ∃ P : Fin n → Law, means P = z ∧ joint P ∈ fixed I z ∧
      IsMaxOn entropy (fixed I z) (joint P) ∧ entropy (joint P) = value I z ∧
      (∀ x ∈ points A I b, joint P x = exp (-value I z)) ∧
      1 / (√constant)^r * (exp (value I z) / √(S A P).det) ≤ ((points A I b).ncard:ℝ) ∧
      ((points A I b).ncard:ℝ) ≤ 2^r * (exp (value I z) / √(S A P).det) := by
  refine ⟨uniqueMean tu box fin ne,fun z hz mz => ?_⟩
  obtain ⟨P,_,_,_,hp,mx,_⟩ := productMaximum box hz.1
  exact ⟨P,(jointAvg P).symm.trans hp.2.2,hp,mx,(maximumValue hp mx).symm,
    anyOptimum tu box fin ne hz mz hp mx⟩

end Mass.Rays
