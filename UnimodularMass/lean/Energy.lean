import Tagged

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def delta (q : Pair n) : Param n := fun i => ((q.1 i:ℝ) - q.2 i)/2
def flipAt (i : Fin n) (q : Pair n) : Pair n :=
  (fun j => if j=i then q.2 j else q.1 j,fun j => if j=i then q.1 j else q.2 j)

theorem flipSum (i : Fin n) (q : Pair n) : (flipAt i q).1 + (flipAt i q).2 = q.1+q.2 := by
  ext j
  simp only [flipAt,Pi.add_apply]; split <;> simp [add_comm]

theorem flipWeight (p : Fin n → Law) (a : Param n) (i : Fin n) (q : Pair n) :
    W p a (flipAt i q) = W p a q := by
  rw [W,W,flipSum,joint,joint,joint,joint,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [flipAt]; split <;> simp [mul_comm]

theorem decorrelate (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) {i j : Fin n} (h : i ≠ j) :
    ∑ q ∈ halves A l u b, delta q i * delta q j * W p a q = 0 := by
  let s := halves A l u b
  let f := fun q => delta q i * delta q j * W p a q
  have mem (q : Pair n) (hq : q ∈ s) : flipAt i q ∈ s := by
    obtain ⟨hx,e⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨?_,by rw [flipSum,e]⟩
    rw [mem_product] at hx ⊢
    obtain ⟨⟨x,y⟩,z,w⟩ := (show (l ≤ q.1 ∧ q.1 ≤ u) ∧ (l ≤ q.2 ∧ q.2 ≤ u)
      from ⟨mem_Icc.mp hx.1,mem_Icc.mp hx.2⟩)
    simp only [mem_Icc,Pi.le_def,flipAt]
    refine ⟨⟨fun j => ?_,fun j => ?_⟩,fun j => ?_,fun j => ?_⟩
    all_goals split <;> first | exact x _ | exact y _ | exact z _ | exact w _
  have inv (q : Pair n) : flipAt i (flipAt i q) = q := by
    ext k <;> simp only [flipAt] <;> split <;> rfl
  have e : ∑ q ∈ s, f q = ∑ q ∈ s, - f q := by
    apply sum_bij' (fun q _ => flipAt i q) (fun q _ => flipAt i q) mem mem
      (fun q _ => inv q) (fun q _ => inv q)
    intro q _
    unfold f
    rw [flipWeight]
    simp [delta,flipAt,h.symm]
    ring
  rw [sum_neg_distrib] at e
  change ∑ q ∈ s, f q = 0
  linarith

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h
theorem deltaVariance (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (i : Fin n) :
    ∑ q ∈ halves A l u b, delta q i ^2 * W p a q ≤
      (p i).variance * ∑ q ∈ halves A l u b, W p a q := by
  let f (x : Vec n) := Trunc.x (p i) (x i)^2
  calc
    _ ≤ ∑ q ∈ halves A l u b, (f q.1 * W p a q + f q.2 * W p a q)/2 := by
      apply sum_le_sum
      intro q _
      have e : delta q i ^ 2 ≤ (f q.1 + f q.2)/2 := by
        unfold delta f Trunc.x
        nlinarith [sq_nonneg ((q.1 i : ℝ) + q.2 i - 2*(p i).mean)]
      rw [← add_mul,← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right e (Wnn _ _ _)
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,← swapSum]
      linarith [show ∑ q ∈ halves A l u b, f q.1 * W p a q ≤ _ from h.halfVariance tu hb m i]
end SupportBox

theorem pd (A : Mat r n) (p : Fin n → Law) : (S A p).PosDef := by
  have v : (diagonal (fun i => (p i).variance)).PosSemidef :=
    PosSemidef.diagonal fun i => (p i).vnn
  have d : (diagonal (fun _ : Fin r => (1:ℝ)/12)).PosDef :=
    PosDef.diagonal fun _ => by norm_num
  simpa [S] using (d.posSemidef_add (v.mul_mul_conjTranspose_same (liftA A)))

def pull (A : Mat r n) (M : Sq r) := (liftA A)ᵀ * M * liftA A

theorem pullQuad (A : Mat r n) (M : Sq r) (x : Param n) :
    quad M (liftA A *ᵥ x) = quad (pull A M) x := by
  rw [quad,quad,pull,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

theorem pullNN (A : Mat r n) {M : Sq r} (h : M.PosDef) (i : Fin n) :
    0 ≤ pull A M i i := by
  have e := h.posSemidef.conjTranspose_mul_mul_same (liftA A)
  simpa [pull] using e.diag_nonneg (i := i)

theorem inverseTrace (A : Mat r n) (p : Fin n → Law) :
    ∑ i, pull A (S A p)⁻¹ i i * (p i).variance = (r:ℝ) - ((S A p)⁻¹).trace / 12 := by
  let M := (S A p)⁻¹
  have e : M * S A p = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (detPositive A p).ne')
  have v := congrArg Matrix.trace e
  rw [S,Matrix.mul_add,trace_add,trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_one,Fintype.card_fin] at v
  simp only [Matrix.trace,diag_apply,Matrix.mul_diagonal,← sum_mul] at v
  change ∑ i, pull A M i i * (p i).variance = (r:ℝ) - M.trace / 12
  unfold pull Matrix.trace
  simp only [diag_apply]
  linarith

theorem meanEnergy (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (B : Sq n) :
    ∑ q ∈ halves A l u b, quad B (delta q) * W p a q =
    ∑ i, B i i * ∑ q ∈ halves A l u b, delta q i ^ 2 * W p a q := by
  simp only [quad,mulVec,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ i)]
  · apply sum_congr rfl; intros; ring
  · intro j _ ne
    have e := congrArg (fun x => B i j * x) (decorrelate A p l u b a ne.symm)
    simp only [mul_sum,mul_zero] at e
    rw [← e]
    apply sum_congr rfl; intros; ring

def charge (A : Mat r n) (p : Fin n → Law) (q : Pair n) :=
  quad (S A p)⁻¹ (liftA A *ᵥ delta q) + ((S A p)⁻¹).trace / 12

theorem SupportBox.expectedCharge {A : Mat r n} {p : Fin n → Law} {l u : Vec n}
    {b : Vec r} (h : SupportBox p l u) {a : Param n} (tu : A.IsTotallyUnimodular)
    (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t) :
    ∑ q ∈ halves A l u b, charge A p q * W p a q ≤
      r * ∑ q ∈ halves A l u b, W p a q := by
  simp only [charge,pullQuad,add_mul,sum_add_distrib,meanEnergy,← mul_sum]
  refine le_trans (add_le_add_left (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h.deltaVariance tu hb m i) (pullNN A (pd A p).inv i))) _) ?_
  simp only [← mul_assoc,← sum_mul,inverseTrace]
  exact le_of_eq (by ring)
end Mass
