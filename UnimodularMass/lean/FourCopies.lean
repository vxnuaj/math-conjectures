import Theorem

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Four
variable {r n : ℕ}

abbrev FourVec (n : ℕ) := Pair n × Pair n
def pairs (l u : Vec n) := Icc l u ×ˢ Icc l u
def merge (x : Pair n) := x.1 + x.2
def both (q : FourVec n) := (merge q.1,merge q.2)
def pool (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  (pairs l u ×ˢ pairs l u).filter fun q =>
    A *ᵥ (merge q.1 + merge q.2) = b+b+(b+b)
def weight (p : Fin n → Law) (a : Param n) (q : FourVec n) :=
  W p a q.1 * W p a q.2
def clone {α : Type} (p : Fin n → α) (i : Fin (n+n)) :=
  Sum.elim p p (finSumFinEquiv.symm i)
def block (q : FourVec n) : Pair (n+n) := (pack q.1,pack q.2)

theorem mergeSum {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (t : Vec n) :
    ∑ q ∈ pairs l u with merge q = t, joint p q.1 * joint p q.2 = joint h.doubled t := by
  rw [h.jointDouble]
  apply sum_bij' (fun q _ => q.1) (fun x _ => (x,t-x))
  · intro q hq
    obtain ⟨g,rfl⟩ := mem_filter.mp hq
    rw [splitMem,merge,add_sub_cancel_left]
    exact mem_product.mp g
  · intro x hx
    exact mem_filter.mpr ⟨mem_product.mpr (splitMem.mp hx),add_sub_cancel _ _⟩
  · intro q hq; rw [← (mem_filter.mp hq).2,merge,add_sub_cancel_left]
  · intros; rfl
  · intro q hq; rw [← (mem_filter.mp hq).2,merge,add_sub_cancel_left]

theorem compress {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (A : Mat r n) (b : Vec r) (a : Param n) (g : Pair n → ℝ) :
    ∑ q ∈ pool A l u b, g (both q) * weight p a q =
      ∑ v ∈ halves A (l+l) (u+u) (b+b), g v * W h.doubled a v := by
  have mem {v : Pair n} (hv : v ∈ pairs l u) : merge v ∈ Icc (l+l) (u+u) := by
    simp only [pairs,mem_product,mem_Icc] at hv
    exact mem_Icc.mpr ⟨add_le_add hv.1.1 hv.2.1,add_le_add hv.1.2 hv.2.2⟩
  rw [← sum_fiberwise_of_maps_to (g := both) (s := pool A l u b)
    (t := halves A (l+l) (u+u) (b+b)) (by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem (mem_product.mp h1).1,
        mem (mem_product.mp h1).2⟩,h2⟩)]
  apply sum_congr rfl
  rintro ⟨s,t⟩ hst
  have H : A *ᵥ (s+t) = b+b+(b+b) := (mem_filter.mp hst).2
  have E : {q ∈ pool A l u b | both q = (s,t)} =
      {q ∈ pairs l u | merge q = s} ×ˢ {q ∈ pairs l u | merge q = t} := by
    ext ⟨x,y⟩
    simp only [pool,mem_filter,mem_product,both,Prod.mk.injEq]
    constructor
    · tauto
    · rintro ⟨⟨x1,rfl⟩,y1,rfl⟩; exact ⟨⟨⟨x1,y1⟩,H⟩,rfl,rfl⟩
  rw [E,W,← mergeSum h s,← mergeSum h t,sum_mul_sum,← sum_product',sum_mul,mul_sum]
  apply sum_congr rfl
  intro q hq
  have e := (mem_filter.mp (mem_product.mp hq).1).2
  have f := (mem_filter.mp (mem_product.mp hq).2).2
  have m : means h.doubled = means p + means p := funext h.doubleMean
  have F : factor2 h.doubled a (s+t) = factor2 p a s * factor2 p a t := by
    rw [factor2,factor2,factor2,← exp_add,← dotProduct_add,m]
    congr 2
    ext; simp [liftV]; ring
  simp only [both,e,f,F,weight,W,← show merge q.1 = q.1.1+q.1.2 from rfl,
    ← show merge q.2 = q.2.1+q.2.2 from rfl]
  ring

theorem dupAction (A : Mat r n) (v : Pair n) :
    dup A *ᵥ pack v = A *ᵥ merge v := by
  ext i
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := n)),Fintype.sum_sum_type]
  simp only [dup,pack,joinVec,merge,submatrix_apply,id_eq,Pi.add_apply,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib]

theorem tiltClone (p : Fin n → Law) (a : Param n) (v : Pair n) :
    tilt (clone p) (clone a) (pack v) = W p a v := by
  rw [Wtilt,tilt,tilt,tilt,joint,joint,joint,dotProduct,dotProduct,dotProduct]
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := n)),Fintype.sum_sum_type,
    ← Equiv.prod_comp (finSumFinEquiv (m := n) (n := n)),Fintype.prod_sum_type]
  simp only [clone,pack,joinVec,Pi.sub_apply,means,liftV,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,exp_add]
  ring

theorem expand (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (g : Pair (n+n) → ℝ) :
    ∑ q ∈ halves (dup A) (pack (l,l)) (pack (u,u)) (b+b), g q * W (clone p) (clone a) q =
    ∑ v ∈ pool A l u b, g (block v) * weight p a v := by
  have e (q : FourVec n) : block q ∈ halves (dup A) (pack (l,l)) (pack (u,u)) (b+b) ↔
      q ∈ pool A l u b := by
    simp only [halves,pool,pairs,block,mem_filter,mem_product,mem_Icc,packLe,
      mulVec_add,dupAction]
    tauto
  symm
  apply sum_bij' (fun v _ => block v) (fun q _ => (unpack q.1,unpack q.2))
  · exact fun q => (e q).mpr
  · intro q hq; apply (e _).mp; simpa [block]
  · intros; simp [block]
  · intros; simp [block]
  · intro v _
    simp only [block,Wtilt,tiltClone,weight]
end Mass.Four
