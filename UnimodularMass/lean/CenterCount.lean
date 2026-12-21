import TiltSites
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {w : Fin n → ℤ → ℝ}

theorem centerLe (c : Center A l u b) : l ≤ u := by
  obtain ⟨z,_,h⟩ := c
  intro i
  rcases h i with e|e
  · exact Int.cast_le (R := ℝ) |>.mp (e.1.trans e.2).le
  exact e.1.le

theorem optimum (c : Center A l u b) (s : ∀ i, Site (w i) (l i) (u i)) :
    ∃ (p : Fin n → Law) (a : Param r) (Z : ℝ), 0 < Z ∧ SupportBox p l u ∧ Central A p b ∧
      (∀ t, Z ≤ ∑ x ∈ Icc l u, raw A w b t x) ∧
      ∀ y, count A l u w y * exp (a ⬝ᵥ (liftV y - liftV b)) = mass A p y * Z := by
  obtain ⟨a,m⟩ := opt c s
  obtain ⟨p,Z,pos,h,e⟩ := tiltProduct (A := A) s (centerLe c) b a
  refine ⟨p,a,Z,pos,h,?_,?_,?_⟩
  · funext j
    have t := stat m j
    have zero : ∑ x ∈ Icc l u, (((A *ᵥ x) j:ℝ) - b j) * joint p x = 0 := by
      apply (mul_left_inj' pos.ne').mp
      rw [sum_mul,zero_mul,← t]
      exact sum_congr rfl fun x hx => by rw [e x hx,mul_assoc]
    have eq (x) : ((A *ᵥ x) j:ℝ) = ∑ i, liftA A j i * (x i:ℝ) := by
      simp [mulVec,dotProduct,liftA]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,h.norm,mul_one,eq,sum_mul,mul_assoc] at zero
    rw [sum_comm] at zero
    rw [← sub_eq_zero]
    refine Eq.trans ?_ zero
    apply congrArg (fun t : ℝ => t - (b j:ℝ))
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,h.single i (fun z => (z:ℝ))]
    rfl
  · intro t
    refine le_trans ?_ (m t)
    rw [sum_congr rfl e,← sum_mul,h.norm,one_mul]
  intro y
  rw [h.event,count,count,sum_mul,sum_mul]
  apply sum_congr rfl
  intro x hx
  have t := e x (mem_filter.mp hx).1
  rw [raw,out,(mem_filter.mp hx).2] at t
  exact t

/-- Both determinant estimates at a minimizing tilt, plus a simultaneous
pointwise comparison at all the translated demands. -/
theorem centerCount (tu : A.IsTotallyUnimodular) (c : Center A l u b)
    (s : ∀ i, Site (w i) (l i) (u i)) :
    ∃ (p : Fin n → Law) (a : Param r) (Z : ℝ), 0 < Z ∧ SupportBox p l u ∧ Central A p b ∧
      Z = ∑ x ∈ Icc l u, raw A w b a x ∧ (∀ t, Z ≤ ∑ x ∈ Icc l u, raw A w b t x) ∧
      1 / (√constant)^r / √(S A p).det * Z ≤ count A l u w b ∧
      count A l u w b ≤ 2^r / √(S A p).det * Z ∧
      0 < count A l u w b ∧
      ∀ y, count A l u w y * exp (a ⬝ᵥ (liftV y - liftV b)) ≤
        (2*√constant)^r * count A l u w b := by
  obtain ⟨p,t,Z,pos,h,hc,low,eq⟩ := optimum c s
  have E := eq b
  rw [sub_self,dotProduct_zero,exp_zero,mul_one] at E
  have H : 0 < count A l u w b := E.symm ▸ mul_pos (massPositive tu hc) pos
  have d := detPositive A p
  have pc : 0 < constant := by unfold constant; positivity
  have lo := mul_le_mul_of_nonneg_right (centralSharp tu p b hc) pos.le
  refine ⟨p,t,Z,pos,h,hc,?_,low,lo.trans_eq E.symm,
    E.trans_le (mul_le_mul_of_nonneg_right (upperSharp tu p b) pos.le),H,?_⟩
  · rw [← sum_fiberwise_of_maps_to (s := Icc l u) (t := outputs A l u) (g := A.mulVec)
      (fun x hx => mem_image_of_mem _ hx)]
    have e (y : Vec r) :
        ∑ x ∈ fiber A (Icc l u) y, raw A w b t x = mass A p y * Z := by
      rw [← eq,count,sum_mul]
      exact sum_congr rfl fun x hx => by rw [raw,out,(mem_filter.mp hx).2]
    change Z = ∑ y ∈ outputs A l u, ∑ x ∈ fiber A (Icc l u) y, raw A w b t x
    simp_rw [e]
    rw [← sum_mul,h.total,one_mul]
  intro y
  rw [eq,E]
  refine (mul_le_mul_of_nonneg_right (upperSharp tu p y) pos.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (2*√constant)^r))
  apply le_of_eq
  rw [mul_pow]
  field_simp

end Mass.Counting
