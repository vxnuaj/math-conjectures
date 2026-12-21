import ReplicaContrast

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Replicas
variable {n m r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r}

def join (x y : Sheet n m) : Sheet n (m+m) := fun i => joinVec (x i) (y i)

theorem takeFst (x y : Sheet n m) : fstHalf (join x y) = x := by
  funext i j
  simp only [fstHalf,join,joinVec,Function.comp_apply,leftIx,
    Equiv.symm_apply_apply,Sum.elim_inl]

theorem takeSnd (x y : Sheet n m) : sndHalf (join x y) = y := by
  funext i j
  simp only [sndHalf,join,joinVec,Function.comp_apply,rightIx,
    Equiv.symm_apply_apply,Sum.elim_inr]

theorem takeJoin (x : Sheet n (m+m)) : join (fstHalf x) (sndHalf x) = x := by
  funext i j
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective j
  cases z <;> simp only [join,joinVec,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inl,Sum.elim_inr,fstHalf,sndHalf,leftIx,rightIx]

theorem totalBoth (x : Sheet n (m+m)) : total x = (both x).1 + (both x).2 := by
  funext i
  unfold total
  rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := m)),Fintype.sum_sum_type]
  rfl

theorem joinMem (x y : Sheet n m) (hx : x ∈ sheetBox m l u) (hy : y ∈ sheetBox m l u) :
    join x y ∈ sheetBox (m+m) l u := by
  apply mem.mpr
  intro i j
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective j
  cases z with
  | inl t =>
    change fstHalf (join x y) i t ∈ _
    rw [takeFst]
    exact mem.mp hx i t
  | inr t =>
    change sndHalf (join x y) i t ∈ _
    rw [takeSnd]
    exact mem.mp hy i t

theorem joinBase (p : Fin n → Law) (x y : Sheet n m) :
    base p (join x y) = base p x * base p y := by
  unfold base
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← Equiv.prod_comp (finSumFinEquiv (m := m) (n := m)),Fintype.prod_sum_type]
  simp only [join,joinVec,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem joinedSum (m : ℕ) (l u : Vec n) (g : Sheet n (m+m) → ℝ) :
    ∑ x ∈ sheetBox (m+m) l u, g x =
      ∑ y ∈ sheetBox m l u, ∑ z ∈ sheetBox m l u, g (join y z) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun q _ => join q.1 q.2) (fun x _ => (fstHalf x,sndHalf x)) ?_ ?_ ?_ ?_ ?_
  · exact fun q hq => joinMem _ _ (mem_product.mp hq).1 (mem_product.mp hq).2
  · intro x hx
    exact mem_product.mpr ⟨mem.mpr (fun i j => mem.mp hx i (leftIx j)),
      mem.mpr (fun i j => mem.mp hx i (rightIx j))⟩
  · intro q _
    rw [takeFst,takeSnd]
  · exact fun x _ => takeJoin x
  · intro q _
    rfl

theorem joinedPush (h : SupportBox p l u) (m : ℕ) (g : Pair n → ℝ) :
    ∑ x ∈ sheetBox (m+m) l u, g (both x) * base p x =
    ∑ v ∈ Icc (m • l) (m • u) ×ˢ Icc (m • l) (m • u),
      g v * (joint (conv h m) v.1 * joint (conv h m) v.2) := by
  rw [joinedSum,sum_product]
  simp only [both,takeFst,takeSnd,joinBase,← mul_assoc]
  refine Eq.trans ?_ ((project h m (fun y => ∑ z ∈ Icc (m • l) (m • u),
    g (y,z) * joint (conv h m) z)).trans ?_)
  · apply sum_congr rfl
    intro x _
    rw [← project h m (fun z => g (total x,z)),sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem bothPush (h : SupportBox p l u) (A : Mat r n) (b : Vec r) (m : ℕ) (a : Param n)
    (g : Pair n → ℝ) :
    av A p l u b a (fun x : Sheet n (m+m) => g (both x)) =
    ∑ v ∈ halves A (m • l) (m • u) (m • b), g v * W (conv h m) a v := by
  have E : means (conv h m) = (m:ℝ) • means p := funext (mean h m)
  have H (x : Sheet n (m+m)) : bias p (m+m) a (total x) =
      factor2 (conv h m) a ((both x).1 + (both x).2) := by
    rw [bias,factor2,E,Nat.cast_add,add_smul,totalBoth]
  rw [av,pool,sum_filter,halves,sum_filter]
  convert joinedPush h m (fun v => if A *ᵥ (v.1+v.2) = m • b + m • b then
      g v * factor2 (conv h m) a (v.1+v.2) else 0) using 1
  · apply sum_congr rfl
    intro x _
    rw [weight,H,totalBoth,add_smul]
    split <;> ring
  · apply sum_congr rfl
    intro v _
    unfold W
    split <;> ring

end Mass.Replicas
