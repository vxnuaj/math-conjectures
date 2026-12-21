import Halves

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def leftIx (i : Fin n) : Fin (n+n) := finSumFinEquiv (Sum.inl i)
def rightIx (i : Fin n) : Fin (n+n) := finSumFinEquiv (Sum.inr i)
def dup (A : Mat r n) : Mat r (n+n) :=
  A.submatrix id (Sum.elim id id ∘ finSumFinEquiv.symm)

def tag (A : Mat r n) (i : Fin n) : Mat (r+1) (n+n) :=
  ((dup A).fromRows 1).submatrix
    (Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr (leftIx i)) ∘ finSumFinEquiv.symm) id

theorem tagTU {A : Mat r n} (tu : A.IsTotallyUnimodular) (i : Fin n) :
    (tag A i).IsTotallyUnimodular := by
  have e : (dup A).IsTotallyUnimodular := tu.submatrix _ _
  exact ((fromRows_one_isTotallyUnimodular_iff _).mpr e).submatrix _ _

def pack (q : Pair n) := joinVec q.1 q.2
def unpack (v : Vec (n+n)) : Pair n := (v ∘ leftIx,v ∘ rightIx)

@[simp] theorem unPack (q : Pair n) : unpack (pack q) = q := by
  simp only [unpack,leftIx,rightIx,pack,joinVec,Function.comp_def,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Prod.mk.eta]

@[simp] theorem packUn (v : Vec (n+n)) : pack (unpack v) = v := by
  ext j
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective j
  cases x <;> simp only [unpack,leftIx,rightIx,pack,joinVec,Function.comp_def,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem packLe (x y : Pair n) : pack x ≤ pack y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  simp only [Pi.le_def,pack,joinVec,Function.comp_apply]
  rw [← (finSumFinEquiv (m := n) (n := n)).forall_congr_right]
  simp

def target (b : Vec r) : Vec (r+1) := joinVec (b+b) (0 : Vec 1)
def direction (r : ℕ) : Vec (r+1) := joinVec (0 : Vec r) (1 : Vec 1)

theorem tagPair (q : Pair n) (A : Mat r n) (b : Vec r) (i : Fin n) (k : ℤ) :
    tag A i *ᵥ pack q = line (target b) (direction r) k ↔
    A *ᵥ (q.1+q.2) = b+b ∧ q.1 i = k := by
  have e (j : Fin r) :
      (tag A i *ᵥ pack q) (finSumFinEquiv (Sum.inl j)) = (A *ᵥ (q.1+q.2)) j := by
    simp only [mulVec,dotProduct]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := n)), Fintype.sum_sum_type]
    simp only [tag,pack,joinVec,submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,fromRows_apply_inl,dup,id_eq,Pi.add_apply,mul_add,sum_add_distrib]
  have d (j : Fin 1) :
      (tag A i *ᵥ pack q) (finSumFinEquiv (Sum.inr j)) = q.1 i := by
    simp only [mulVec,dotProduct,tag,submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inr,fromRows_apply_inr,id_eq,Matrix.one_apply,ite_mul,zero_mul,one_mul]
    simp only [sum_ite_eq,mem_univ,if_true,pack,joinVec,leftIx,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl]
  rw [funext_iff,← (finSumFinEquiv (m := r) (n := 1)).forall_congr_right]
  simp only [Sum.forall,e,d,line,target,direction,Pi.add_apply,Pi.smul_apply,joinVec,
    Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    Pi.one_apply,mul_zero,add_zero,zero_add,smul_eq_mul,mul_one,forall_const]
  rw [← funext_iff]
  rfl

theorem tagFiber (q : Pair n) (A : Mat r n) (l u : Vec n) (b : Vec r) (i : Fin n) (k : ℤ) :
    pack q ∈ fiber (tag A i) (Icc (pack (l,l)) (pack (u,u))) (line (target b) (direction r) k) ↔
      q ∈ (halves A l u b).filter fun q => q.1 i = k := by
  simp only [fiber,mem_filter,tagPair,halves,mem_product,mem_Icc,packLe]
  tauto

def siteExp (p : Law) (a : ℝ) (k : ℤ) := exp (a * Trunc.x p k)

theorem siteTilt {p : Law} {l u : ℤ} (h : Site p.p l u) (a : ℝ)
    (c : Prop) [Decidable c] :
    Site (fun k => (if c then 1 else p.p k) * siteExp p a k) l u := by
  constructor
  · intro i hl hu
    exact mul_pos (by split; exact one_pos; exact h.pos i hl hu) (exp_pos _)
  intro i hl hu
  rw [mul_mul_mul_comm,mul_pow]
  have e : siteExp p a (i-1) * siteExp p a (i+1) = siteExp p a i ^ 2 := by
    unfold siteExp Trunc.x
    rw [← exp_add,sq,← exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · simp
  exact h.lc i hl hu

def tagged (p : Fin n → Law) (a : Param n) (i : Fin n) (j : Fin (n+n)) :=
  Sum.elim (fun s k => (if s = i then 1 else (p s).p k) * siteExp (p s) (a s) k)
    (fun s k => (p s).p k * siteExp (p s) (a s) k) (finSumFinEquiv.symm j)

theorem taggedSite {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (a : Param n) (i : Fin n) (j : Fin (n+n)) :
    Site (tagged p a i j) (pack (l,l) j) (pack (u,u) j) := by
  simp only [tagged,pack,joinVec,Function.comp_apply]
  cases finSumFinEquiv.symm j with
  | inl s => exact siteTilt (h.site s) _ (s = i)
  | inr s => exact siteTilt (h.site s) _ False

theorem tagWeight (p : Fin n → Law) (a : Param n) (i : Fin n) (q : Pair n) :
    W p a q = (p i).p (q.1 i) * wt (tagged p a i) (pack q) := by
  have E (x : Vec n) : (∏ j, siteExp (p j) (a j) (x j)) =
      exp (a ⬝ᵥ (liftV x - means p)) := (exp_sum _ _).symm
  have J : joint p q.1 = (p i).p (q.1 i) * ∏ j, if j=i then 1 else (p j).p (q.1 j) := by
    have w : (∏ j, if j=i then (p j).p (q.1 j) else 1) = (p i).p (q.1 i) := by
      simp [prod_ite_eq']
    rw [← w, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    split <;> simp
  rw [show W p a q = _ from Wtilt p a q.1 q.2,wt,
    ← Equiv.prod_comp (finSumFinEquiv (m := n) (n := n)),Fintype.prod_sum_type]
  simp only [tagged,pack,joinVec,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,
    Sum.elim_inr,prod_mul_distrib,E,tilt,J]
  unfold joint
  ring

def marginal (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (i : Fin n) (k : ℤ) := ∑ q ∈ halves A l u b with q.1 i = k, W p a q

theorem marginalCount (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (i : Fin n) (k : ℤ) :
    marginal A p l u b a i k = (p i).p k *
      count (tag A i) (pack (l,l)) (pack (u,u)) (tagged p a i)
        (line (target b) (direction r) k) := by
  rw [marginal,count,mul_sum]
  apply sum_bij' (fun q _ => pack q) (fun v _ => unpack v)
  · intro q hq; exact (tagFiber q A l u b i k).mpr hq
  · intro v hv; rw [← tagFiber,packUn]; exact hv
  · intros; simp
  · intros; simp
  · intro q hq
    rw [tagWeight p a i,(mem_filter.mp hq).2]

theorem marginalSum (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (i : Fin n) (g : ℤ → ℝ) :
    ∑ k ∈ Icc (l i) (u i), g k * marginal A p l u b a i k =
    ∑ q ∈ halves A l u b, g (q.1 i) * W p a q := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := fun q : Pair n => q.1 i)
    (t := Icc (l i) (u i)) (fun q hq =>
      Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hq).1).1 i)
        (fun q => g (q.1 i) * W p a q))
  apply sum_congr rfl
  intro k _
  rw [marginal,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [(mem_filter.mp hq).2]

theorem centeredCross (s : Finset ℤ) (f g : ℤ → ℝ) (c : ℝ)
    (one : ∑ k ∈ s, f k = ∑ k ∈ s, g k)
    (fm : ∑ k ∈ s, ((k:ℝ)-c) * f k = 0)
    (gm : ∑ k ∈ s, ((k:ℝ)-c) * g k = 0)
    (cmp : (∑ k ∈ s, (k:ℝ) * f k = ∑ k ∈ s, (k:ℝ) * g k) →
      ∑ k ∈ s, (k:ℝ)^2 * f k ≤ ∑ k ∈ s, (k:ℝ)^2 * g k) :
    ∑ k ∈ s, ((k:ℝ)-c)^2 * f k ≤ ∑ k ∈ s, ((k:ℝ)-c)^2 * g k := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,one] at fm gm
  have e : ∑ k ∈ s, (k:ℝ) * f k = ∑ k ∈ s, (k:ℝ) * g k := by linarith
  simp only [sub_sq,add_mul,sub_mul,mul_assoc,mul_left_comm (_:ℝ) c,sum_add_distrib,sum_sub_distrib,← mul_sum,e,one]
  linarith [cmp e]

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h

theorem halfVariance (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (i : Fin n) :
    ∑ q ∈ halves A l u b, Trunc.x (p i) (q.1 i)^2 * W p a q ≤
      (p i).variance * ∑ q ∈ halves A l u b, W p a q := by
  let Z := ∑ q ∈ halves A l u b, W p a q
  have hp : 0 < Z := by
    unfold Z
    rw [h.pairNorm]
    exact h.doubleBox.partPos tu (h.doubleCentral hb) a
  let f := marginal A p l u b a i
  let s := Icc (l i) (u i)
  have norm : ∑ k ∈ s, f k = Z := by
    simpa only [one_mul] using marginalSum A p l u b a i (fun _ => 1)
  have one : ∑ k ∈ s, f k / Z = ∑ k ∈ s, (p i).p k := by
    rw [← sum_div,norm,div_self hp.ne',h.coord]
  have fm : ∑ k ∈ s, Trunc.x (p i) k * (f k / Z) = 0 := by
    simp only [← mul_div_assoc,← sum_div,f,s,marginalSum,h.halfCentered m,zero_div]
  have gm := (Trunc.centered (p i)).tsum_eq
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [Trunc.m1,h.outside i k hk])] at gm
  have cmp := centeredCross s _ _ (p i).mean one fm gm (fun mean =>
    tiltedComparison (tagTU tu i) (taggedSite h a i) (target b) (direction r) (-log Z) 0
      s _ _ (h.positive i) (by
        intro k _
        rw [show f k = _ from marginalCount A p l u b a i k,zero_mul,add_zero,
          exp_neg,exp_log hp]
        ring) one mean)
  have v : (p i).variance = ∑ k ∈ s, ((k:ℝ) - (p i).mean)^2 * (p i).p k :=
    tsum_eq_sum fun k hk => by simp [h.outside i k hk]
  simp only [← mul_div_assoc,← sum_div,← v] at cmp
  rw [← marginalSum A p l u b a i (fun k => Trunc.x (p i) k ^ 2)]
  exact (div_le_iff₀ hp).mp cmp
end SupportBox
end Mass
