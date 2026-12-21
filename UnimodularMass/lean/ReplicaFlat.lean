import ReplicaSymmetry

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} {a : Param n}

def copy {α : Type} (k : ℕ) (p : Fin n → α) (i : Fin (n*k)) := p (finProdFinEquiv.symm i).1

def rep (k : ℕ) (A : Mat r n) : Mat r (n*k) :=
  A.submatrix id (fun z => (finProdFinEquiv.symm z).1)

def flat (x : Sheet n k) (z : Fin (n*k)) :=
  x (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

def expand (v : Vec (n*k)) : Sheet n k := fun i j => v (finProdFinEquiv (i,j))

theorem flatE (v : Vec (n*k)) : flat (expand v) = v := by
  funext z
  exact congrArg v (finProdFinEquiv.apply_symm_apply z)

theorem expandF (x : Sheet n k) : expand (flat x) = x := by
  funext i j
  simp [flat,expand]

theorem repAction (A : Mat r n) (x : Sheet n k) :
    rep k A *ᵥ flat x = A *ᵥ total x := by
  ext i
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := k)),Fintype.sum_prod_type]
  simp only [flat,rep,total,mul_sum,submatrix_apply,id_eq,Equiv.symm_apply_apply]

theorem flatMem (x : Sheet n k) :
    flat x ∈ Icc (copy k l) (copy k u) ↔ x ∈ sheetBox k l u := by
  rw [mem,mem_Icc]
  constructor
  · intro h i j
    simpa only [mem_Icc,copy,flat,Equiv.symm_apply_apply] using
      And.intro (h.1 (finProdFinEquiv (i,j))) (h.2 (finProdFinEquiv (i,j)))
  · intro h
    exact ⟨fun z => (mem_Icc.mp (h _ _)).1,fun z => (mem_Icc.mp (h _ _)).2⟩

theorem flatPool (x : Sheet n k) :
    flat x ∈ fiber (rep k A) (Icc (copy k l) (copy k u)) (k • b) ↔ x ∈ pool A k l u b := by
  simp only [fiber,pool,mem_filter,flatMem,repAction]

theorem flatSum (A : Mat r n) (l u : Vec n) (b : Vec r) (g : Vec (n*k) → ℝ) :
    ∑ v ∈ fiber (rep k A) (Icc (copy k l) (copy k u)) (k • b), g v =
    ∑ x ∈ pool A k l u b, g (flat x) := by
  symm
  exact sum_bij' (fun x _ => flat x) (fun v _ => expand v)
    (fun _ hx => (flatPool _).mpr hx) (fun v hv => (flatPool _).mp (by rwa [flatE]))
    (fun x _ => expandF x) (fun v _ => flatE v) (fun _ _ => rfl)

theorem copyTilt (p : Fin n → Law) (a : Param n) (x : Sheet n k) :
    tilt (copy k p) (copy k a) (flat x) = weight p a x := by
  unfold tilt weight bias base joint dotProduct
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := k)),Fintype.prod_prod_type,
      ← Equiv.sum_comp (finProdFinEquiv (m := n) (n := k)),Fintype.sum_prod_type]
  simp only [copy,flat,total,means,liftV,Equiv.symm_apply_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]

theorem copySupport (h : SupportBox p l u) (k : ℕ) :
    SupportBox (copy k p) (copy k l) (copy k u) :=
  ⟨fun _ => h.site _, fun _ => h.outside _⟩

theorem copyCentral (hb : Central A p b) (k : ℕ) :
    Central (rep k A) (copy k p) (k • b) := by
  funext i
  have he := congrFun hb i
  simp only [mulVec,dotProduct] at he ⊢
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := k)),Fintype.sum_prod_type]
  simp only [liftA,rep,copy,map_apply,submatrix_apply,id_eq,Equiv.symm_apply_apply,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at he ⊢
  rw [he]
  simp

end Mass.Replicas
