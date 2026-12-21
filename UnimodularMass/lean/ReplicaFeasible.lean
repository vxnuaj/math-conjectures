import ReplicaOrder

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} {a : Param n} {h : SupportBox p l u} {q : Sheet n k → ℝ}

/-- Every entry has its required mean. The support is the original product box
cut by the equation on the vector of totals. -/
structure Feasible (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (q : Sheet n k → ℝ) : Prop extends OnSet (pool A k l u b) q where
  mean : ∀ i j, ∑ x ∈ pool A k l u b, (x i j:ℝ) * q x = (p i).mean

def law (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n)
    (x : Sheet n k) := if x ∈ pool A k l u b then weight p a x / Z h A b k a else 0

def kl (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (q : Sheet n k → ℝ) := ∑ x ∈ pool A k l u b, relative (q x) (base p x)

theorem onFiber (h : SupportBox p l u) (a : Param n) {x : Sheet n k}
    (hx : x ∈ pool A k l u b) : law h A b k a x = weight p a x / Z h A b k a := if_pos hx

theorem feasible (tu : A.IsTotallyUnimodular) (hb : Central A p b) (m : MinTilt h A b k a) :
    Feasible A p l u b (law h A b k a) := by
  have z := pos h tu hb k a
  constructor
  · constructor
    · intro x
      unfold law
      split
      · exact div_nonneg (weightNN p a x) z.le
      · exact le_rfl
    · exact fun x hx => if_neg hx
    · rw [sum_congr rfl (fun _ hx => onFiber h a hx),← sum_div,norm h,div_self z.ne']
  intro i j
  rw [sum_congr rfl (g := fun x => (x i j:ℝ) * weight p a x / Z h A b k a)
    (fun x hx => by rw [onFiber h a hx,mul_div_assoc]),← sum_div,centeredSum m i j,
    mul_div_cancel_right₀ _ z.ne']

theorem affine (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (h : SupportBox p l u) (a : Param n) {x : Sheet n k} (hx : x ∈ pool A k l u b) :
    law h A b k a x = base p x * exp
      ((-log (Z h A b k a) - a ⬝ᵥ ((k:ℝ) • means p)) + a ⬝ᵥ liftV (total x)) := by
  rw [onFiber h a hx,weight,bias,dotProduct_sub,
    show -log (Z h A b k a) - a ⬝ᵥ ((k:ℝ) • means p) + a ⬝ᵥ liftV (total x) =
      (a ⬝ᵥ liftV (total x) - a ⬝ᵥ ((k:ℝ) • means p)) - log (Z h A b k a) by ring,
    exp_sub _ (log _),exp_log (pos h tu hb k a),mul_div_assoc]

theorem lawPos (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (h : SupportBox p l u) (a : Param n) {x : Sheet n k} (hx : x ∈ pool A k l u b) :
    0 < law h A b k a x := by
  rw [affine tu hb h a hx]
  exact mul_pos (basePos h (mem_filter.mp hx).1) (exp_pos _)

theorem affineSum (f : Feasible A p l u b q) (γ : ℝ) (a : Param n) :
    ∑ x ∈ pool A k l u b, q x * (γ + a ⬝ᵥ liftV (total x)) =
      γ + a ⬝ᵥ ((k:ℝ) • means p) := by
  rw [sum_congr rfl (g := fun x => (γ + a ⬝ᵥ liftV (total x)) * q x)
    (fun x _ => mul_comm _ _)]
  simp only [add_mul,sum_add_distrib,← mul_sum,f.norm,mul_one,dotProduct,liftV,total,Int.cast_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [f.mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,means,Pi.smul_apply,
    smul_eq_mul]

end Mass.Replicas
