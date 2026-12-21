import FitMean

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Counting
variable {n r : ℕ} {l u L U : Vec n} {p : Fin n → Law} {z : Param n}
    {q : Vec n → ℝ} {B : Finset (Vec n)} {A : Mat r n} {b : Vec r}

theorem divergence (h : OnSet B q)
    (ac : ∀ x ∈ B, q x ≠ 0 → joint p x ≠ 0) :
    0 ≤ ∑ x ∈ B, relative (q x) (joint p x) := by
  let T := B.filter fun x => q x ≠ 0
  have off (x) (hx : x ∈ B) (no : x ∉ T) : q x = 0 :=
    Classical.byContradiction fun e => no (mem_filter.mpr ⟨hx,e⟩)
  have s : ∑ x ∈ T, q x = 1 := (sum_subset (filter_subset _ _) off).trans h.norm
  have e : ∑ x ∈ T, joint p x ≤ 1 := by
    simpa only [(normalized p).tsum_eq] using
      (normalized p).summable.sum_le_tsum T (fun x _ => nn p x)
  have t := cost T q (joint p) 1 (fun x hx => (h.nn x).lt_of_ne (mem_filter.mp hx).2.symm)
    (fun x hx => (nn p x).lt_of_ne (ac x (mem_filter.mp hx).1 (mem_filter.mp hx).2).symm)
    one_pos s e
  rw [log_one,neg_zero] at t
  refine t.trans_eq (sum_subset (filter_subset _ _) ?_)
  intro x hx no
  simp [off x hx no]

theorem onBig (h : SupportBox p L U) (sub : Icc L U ⊆ B) : OnSet B (joint p) :=
  ⟨nn p,fun x hx => h.zeroOutside x (mt (@sub x) hx),
    (sum_subset sub (fun _ _ hx => h.zeroOutside _ hx)).symm.trans h.norm⟩

theorem baryProduct (h : SupportBox p L U) (sub : Icc L U ⊆ B) :
    bary B (joint p) = means p := by
  funext i
  unfold bary
  rw [← sum_subset sub (f := fun x => (x i:ℝ)*joint p x)
    (fun x _ hx => by rw [h.zeroOutside x hx,mul_zero]),h.single i (fun j => (j:ℝ))]
  rfl

theorem candidateIff (h : OnSet B q) :
    q ∈ candidates B p ↔ bary B q = means p := by
  have eq (i) : ∑ x ∈ B, Trunc.x (p i) (x i)*q x = bary B q i - means p i := by
    simp only [Trunc.x,sub_mul,sum_sub_distrib,← mul_sum,h.norm,mul_one,bary,means]
  constructor
  · intro d
    exact funext fun i => sub_eq_zero.mp ((eq i).symm.trans (Set.mem_iInter.mp d.2 i))
  intro d
  exact ⟨h,Set.mem_iInter.mpr fun i => (eq i).trans (sub_eq_zero.mpr (congrFun d i))⟩

theorem endsForced (h : OnSet B q) (sub : B ⊆ Icc l u) (m : bary B q = z)
    {x : Vec n} (hx : x ∈ B) (nz : q x ≠ 0) (i : Fin n) :
    ¬ ((z i = l i ∧ l i < x i) ∨ (z i = u i ∧ x i < u i)) := by
  have qp := (h.nn x).lt_of_ne nz.symm
  have eq := congrFun m i
  unfold bary at eq
  rintro (⟨a,e⟩|⟨a,e⟩)
  · have t := sum_lt_sum (s := B) (f := fun y => (l i:ℝ)*q y)
      (g := fun y => (y i:ℝ)*q y)
      (fun y hy => mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((mem_Icc.mp (sub hy)).1 i)) (h.nn y))
      ⟨x,hx,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e) qp⟩
    rw [eq,← mul_sum,h.norm,mul_one,a] at t
    exact lt_irrefl _ t
  have t := sum_lt_sum (s := B) (g := fun y => (u i:ℝ)*q y)
    (f := fun y => (y i:ℝ)*q y)
    (fun y hy => mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((mem_Icc.mp (sub hy)).2 i)) (h.nn y))
    ⟨x,hx,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e) qp⟩
  rw [eq,← mul_sum,h.norm,mul_one,a] at t
  exact lt_irrefl _ t

def fixedMean (B : Finset (Vec n)) (z : Param n) :=
  {q | OnSet B q ∧ bary B q = z}

/-- The product maximizes entropy even over dependent competitors with these means. -/
theorem productMax (hz : z ∈ Set.Icc (liftV l) (liftV u)) :
    ∃ (p : Fin n → Law) (a : Param n), means p = z ∧ OnSet (Icc l u) (joint p) ∧
      IsMaxOn (Hfin (Icc l u)) (fixedMean (Icc l u) z) (joint p) ∧
      (∀ x ∈ Icc l u, joint p x ≠ 0 → log (joint p x) =
        (∑ i, a i * Trunc.x (p i) (x i)) - Hfin (Icc l u) (joint p)) ∧
      ∀ B ⊆ Icc l u, ∀ q ∈ candidates B p, ∀ x ∈ B, q x ≠ 0 → joint p x ≠ 0 := by
  obtain ⟨L,U,lo,hi,h,ends⟩ := trim hz
  obtain ⟨p,G,a,hp,me,e⟩ := fit h
  have sub := Icc_subset_Icc lo hi
  have big := onBig hp sub
  have lin (x) (_ : x ∈ Icc l u) (nx : joint p x ≠ 0) :
      log (joint p x) = (∑ i, a i * Trunc.x (p i) (x i)) - G :=
    e x (Classical.byContradiction fun d => nx (hp.zeroOutside _ d))
  have ac (B) (i : B ⊆ Icc l u) (q) (d : q ∈ candidates B p)
      (x) (hx : x ∈ B) (nz : q x ≠ 0) : joint p x ≠ 0 := by
    apply ne_of_gt
    apply hp.jointPos
    by_contra out
    obtain ⟨j,t⟩ := ends x (i hx) out
    exact endsForced d.1 i (((candidateIff d.1).mp d).trans me) hx nz j t
  have val := cancelAffine ((candidateIff big).mpr (baryProduct hp sub)) (fun _ _ h => h) lin
  have eq : G = Hfin (Icc l u) (joint p) := by
    rw [← sub_eq_zero,← val]
    refine sum_eq_zero fun x _ => ?_
    by_cases d : joint p x = 0
    · simp [relative,d]
    simp [relative,div_self d]
  subst G
  refine ⟨p,a,me,big,?_,lin,ac⟩
  intro q d
  have can := (candidateIff d.1).mpr (d.2.trans me.symm)
  exact sub_nonneg.mp ((divergence d.1 (ac _ (Subset.refl _) q can)).trans_eq
    (cancelAffine can (ac _ (Subset.refl _) q can) lin))

theorem finitePrescribed (tu : A.IsTotallyUnimodular) (hz : z ∈ boxFiber A l u b) :
    ∃ (p : Fin n → Law) (q : Vec n → ℝ), means p = z ∧ OnSet (Icc l u) (joint p) ∧
      IsMaxOn (Hfin (Icc l u)) (fixedMean (Icc l u) z) (joint p) ∧
      q ∈ fixedMean (fiber A (Icc l u) b) z ∧
      IsMaxOn (Hfin (fiber A (Icc l u) b)) (fixedMean (fiber A (Icc l u) b) z) q ∧
      Hfin (Icc l u) (joint p) - log (S A p).det/2 - r * log constant/2 ≤
        Hfin (fiber A (Icc l u) b) q ∧
      Hfin (fiber A (Icc l u) b) q ≤ Hfin (Icc l u) (joint p) - log (S A p).det/2 + r * log 2 := by
  obtain ⟨p,a,me,big,maxi,lin,ac⟩ := productMax hz.1
  have cen : Central A p b := by
    change liftA A *ᵥ means p = liftV b
    rw [me]; exact hz.2
  let T := fiber A (Icc l u) b
  have sub : T ⊆ Icc l u := filter_subset _ _
  obtain ⟨q,d,m,t⟩ := prescribed tu cen (T := T) (fun x hx => (mem_filter.mp hx).2)
    (fun x hx nx => mem_filter.mpr ⟨Classical.byContradiction (fun z => nx (big.off _ z)),hx⟩)
    (ac _ sub) (fun x hx => lin x (sub hx))
  refine ⟨p,q,me,big,maxi,⟨d.1,((candidateIff d.1).mp d).trans me⟩,?_,t⟩
  exact fun _ h => m ((candidateIff h.1).mpr (h.2.trans me.symm))
end Mass.Counting
