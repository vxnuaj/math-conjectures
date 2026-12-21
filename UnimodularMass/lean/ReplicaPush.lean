import ReplicaLaw

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n r k : ℕ} {p : Fin n → Law} {l u : Vec n}

def sheetBox (k : ℕ) (l u : Vec n) : Finset (Sheet n k) :=
  Fintype.piFinset fun i => band k (l i) (u i)

def total (x : Sheet n k) : Vec n := fun i => ∑ j, x i j

def base (p : Fin n → Law) (x : Sheet n k) := ∏ i, ∏ j, (p i).p (x i j)

def pool (A : Mat r n) (k : ℕ) (l u : Vec n) (b : Vec r) :=
  (sheetBox k l u).filter fun x => A *ᵥ total x = k • b

def bias (p : Fin n → Law) (k : ℕ) (a : Param n) (t : Vec n) :=
  exp (a ⬝ᵥ (liftV t - (k:ℝ) • means p))

def weight (p : Fin n → Law) (a : Param n) (x : Sheet n k) :=
  base p x * bias p k a (total x)

theorem mem {x : Sheet n k} :
    x ∈ sheetBox k l u ↔ ∀ i j, x i j ∈ Icc (l i) (u i) := by
  simp only [sheetBox,Fintype.mem_piFinset,bandMem]

theorem inBox {x : Sheet n k} (hx : x ∈ sheetBox k l u) :
    total x ∈ Icc (k • l) (k • u) := by
  have v (i) := within (bandMem.mpr ((mem.mp hx) i))
  exact mem_Icc.mpr ⟨fun i => (mem_Icc.mp (v i)).1,fun i => (mem_Icc.mp (v i)).2⟩

theorem weightNN (p : Fin n → Law) (a : Param n) (x : Sheet n k) : 0 ≤ weight p a x :=
  mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun _ _ => (p i).nonneg _) (exp_pos _).le

variable (h : SupportBox p l u)
include h
theorem basePos {x : Sheet n k} (hx : x ∈ sheetBox k l u) : 0 < base p x :=
  prod_pos fun i _ => prod_pos fun j _ => h.positive i _ (mem.mp hx i j)

theorem group (k : ℕ) (t : Vec n) :
    ∑ x ∈ sheetBox k l u with total x = t, base p x = joint (conv h k) t := by
  simp only [joint,atom]
  rw [prod_univ_sum (fun i => (band k (l i) (u i)).filter fun v => ∑ j, v j = t i)
    (fun i v => ∏ j, (p i).p (v j))]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [sheetBox,mem_filter,Fintype.mem_piFinset,funext_iff,total,forall_and]

theorem project (k : ℕ) (g : Vec n → ℝ) :
    ∑ x ∈ sheetBox k l u, g (total x) * base p x =
    ∑ t ∈ Icc (k • l) (k • u), g t * joint (conv h k) t := by
  refine Eq.trans (sum_fiberwise_of_maps_to (g := total) (s := sheetBox k l u)
    (t := Icc (k • l) (k • u)) (fun _ hx => inBox hx) _).symm ?_
  apply sum_congr rfl
  intro t _
  rw [← group h k t,mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem push (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n) (g : Vec n → ℝ) :
    ∑ x ∈ pool A k l u b, g (total x) * weight p a x =
    ∑ t ∈ fiber A (Icc (k • l) (k • u)) (k • b), g t * tilt (conv h k) a t := by
  have e : means (conv h k) = (k:ℝ) • means p := funext (mean h k)
  simp only [pool,fiber,sum_filter,weight,tilt,e]
  convert project h k (fun t => if A *ᵥ t = k • b then g t * bias p k a t else 0) using 1
  · apply sum_congr rfl
    intro x _
    split <;> ring
  · apply sum_congr rfl
    intro t _
    unfold bias
    split <;> ring

def Z {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n) :=
  part A (conv h k) (k • l) (k • u) (k • b) a

theorem norm (A : Mat r n) (b : Vec r) (k : ℕ) (a : Param n) :
    ∑ x ∈ pool A k l u b, weight p a x = Z h A b k a := by
  simpa only [one_mul,Z,part] using push h A b k a (fun _ => 1)
end Mass.Replicas
