import LimitMeans
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}

theorem boundedCoordinates (tu : A.IsTotallyUnimodular)
    (fin : (points A I b).Finite) :
    ∃ Z : Param n, ∀ l u, inside I l u → ∀ z ∈ boxFiber A l u b, z ∈ Set.Icc (-Z) Z := by
  let Z (i : Fin n) := ∑ x ∈ fin.toFinset, |(x i:ℝ)|
  refine ⟨Z,fun l u sub => ?_⟩
  rw [← integralHull tu]
  apply convexHull_min _ (convex_Icc _ _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,e⟩ := mem_filter.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  have d : x ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨fun i => sub i ⟨lo i,hi i⟩,e⟩
  have le (i) : |(x i:ℝ)| ≤ Z i :=
    single_le_sum (f := fun x => |(x i:ℝ)|) (fun _ _ => abs_nonneg _) d
  exact ⟨fun i => (abs_le.mp (le i)).1,fun i => (abs_le.mp (le i)).2⟩

theorem affineBound {J : Set ℤ} (h : allowed J) :
    ∃ a : ℝ, (∀ y ∈ J, |(y:ℝ)| ≤ y + a) ∨ (∀ y ∈ J, |(y:ℝ)| ≤ -y + a) := by
  rcases h with ⟨l,u,rfl⟩|⟨l,rfl⟩|⟨u,rfl⟩
  · refine ⟨2*|(l:ℝ)|,Or.inl (fun y hy => abs_le.mpr ?_)⟩
    have e : (l:ℝ) ≤ y := Int.cast_le.mpr hy.1
    constructor <;> linarith [neg_le_abs (l:ℝ),abs_nonneg (l:ℝ)]
  · refine ⟨2*|(l:ℝ)|,Or.inl (fun y hy => abs_le.mpr ?_)⟩
    have e : (l:ℝ) ≤ y := Int.cast_le.mpr hy
    constructor <;> linarith [neg_le_abs (l:ℝ),abs_nonneg (l:ℝ)]
  refine ⟨2*|(u:ℝ)|,Or.inr (fun y hy => abs_le.mpr ?_)⟩
  have e : (y:ℝ) ≤ u := Int.cast_le.mpr hy
  constructor <;> linarith [le_abs_self (u:ℝ),abs_nonneg (u:ℝ)]

theorem uniformMoment (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) :
    ∃ M : ℝ, ∀ l u, inside I l u → ∀ q ∈ projected A l u b,
      ∑ x ∈ Icc l u, size x * q x ≤ M := by
  obtain ⟨Z,hZ⟩ := boundedCoordinates tu fin
  choose a ha using fun i => affineBound (box i)
  refine ⟨∑ i, (Z i+a i),?_⟩
  intro l u sub q hq
  have z := hZ l u sub _ (baryMem hq.1 hq.2)
  have h (x) (hx : x ∈ Icc l u) (i) := sub i ⟨(mem_Icc.mp hx).1 i,(mem_Icc.mp hx).2 i⟩
  simp only [size,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rcases ha i with e|e
  · have m : ∑ x ∈ Icc l u, (x i:ℝ)*q x ≤ Z i := z.2 i
    have d := sum_le_sum (s := Icc l u) (fun x hx => mul_le_mul_of_nonneg_right
      (e _ (h _ hx i)) (hq.1.nn x))
    simp only [add_mul,sum_add_distrib,← mul_sum,hq.1.norm,mul_one] at d
    exact d.trans (add_le_add_left m _)
  have m : -Z i ≤ ∑ x ∈ Icc l u, (x i:ℝ)*q x := z.1 i
  have d := sum_le_sum (s := Icc l u) (fun x hx => mul_le_mul_of_nonneg_right
    (e _ (h _ hx i)) (hq.1.nn x))
  simp only [add_mul,neg_mul,sum_add_distrib,sum_neg_distrib,← mul_sum,hq.1.norm,mul_one] at d
  exact d.trans (add_le_add_left (neg_le.mp m) _)

end Mass.Rays
