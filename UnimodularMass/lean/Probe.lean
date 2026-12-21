import Lower

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def probe (A : Mat r n) (i : Fin n) : Mat (r+1) n :=
  (tag A i).submatrix id leftIx

theorem probeAction (A : Mat r n) (i : Fin n) (x : Vec n) (b : Vec r) (k : ℤ) :
    probe A i *ᵥ x = line (joinVec b (0 : Vec 1)) (direction r) k ↔
      A *ᵥ x = b ∧ x i = k := by
  have e (j : Fin r) :
      (probe A i *ᵥ x) (finSumFinEquiv (Sum.inl j)) = (A *ᵥ x) j := by
    simp only [mulVec,dotProduct,probe,tag,submatrix_apply,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl,fromRows_apply_inl,dup,id_eq,leftIx]
  have d (j : Fin 1) :
      (probe A i *ᵥ x) (finSumFinEquiv (Sum.inr j)) = x i := by
    have inj : Function.Injective (leftIx (n := n)) :=
      finSumFinEquiv.injective.comp Sum.inl_injective
    simp only [mulVec,dotProduct,probe,tag,submatrix_apply,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inr,fromRows_apply_inr,id_eq,Matrix.one_apply,
      inj.eq_iff,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,if_true]
  rw [funext_iff,← (finSumFinEquiv (m := r) (n := 1)).forall_congr_right]
  simp only [Sum.forall,e,d,line,direction,Pi.add_apply,Pi.smul_apply,joinVec,
    Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    Pi.one_apply,mul_zero,add_zero,zero_add,smul_eq_mul,mul_one,forall_const]
  rw [← funext_iff]

def bare (p : Fin n → Law) (a : Param n) (i j : Fin n) (k : ℤ) :=
  (if j=i then 1 else (p j).p k) * siteExp (p j) (a j) k

theorem bareWeight (p : Fin n → Law) (a : Param n) (i : Fin n) (x : Vec n) :
    tilt p a x = (p i).p (x i) * wt (bare p a i) x := by
  have w : (∏ j, if j=i then (p j).p (x j) else 1) = (p i).p (x i) := by
    simp [prod_ite_eq']
  rw [← w,wt,← prod_mul_distrib,tilt,joint,dotProduct,exp_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp only [bare,siteExp,Trunc.x,Pi.sub_apply,liftV,means]
  split <;> simp

def sectionMass (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r) (a : Param n)
    (i : Fin n) (k : ℤ) := ∑ x ∈ fiber A (Icc l u) b with x i = k, tilt p a x

theorem sectionCount (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (i : Fin n) (k : ℤ) :
    sectionMass A p l u b a i k = (p i).p k *
      count (probe A i) l u (bare p a i) (line (joinVec b (0 : Vec 1)) (direction r) k) := by
  rw [sectionMass,count,mul_sum]
  apply sum_congr
  · ext x
    simp only [fiber,mem_filter,probeAction,and_assoc]
  · intro x hx; rw [bareWeight p a i,((probeAction _ _ _ _ _).mp (mem_filter.mp hx).2).2]

theorem sectionSum (A : Mat r n) (p : Fin n → Law) (l u : Vec n) (b : Vec r)
    (a : Param n) (i : Fin n) (g : ℤ → ℝ) :
    ∑ k ∈ Icc (l i) (u i), g k * sectionMass A p l u b a i k =
    ∑ x ∈ fiber A (Icc l u) b, g (x i) * tilt p a x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := fun x : Vec n => x i)
    (t := Icc (l i) (u i)) (fun x hx => Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
        (fun x => g (x i) * tilt p a x))
  apply sum_congr rfl
  intro k _
  rw [sectionMass,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h

theorem tiltVariance (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A p l u b a ≤ part A p l u b t)
    (i : Fin n) :
    ∑ q ∈ fiber A (Icc l u) b, Trunc.x (p i) (q i)^2 * tilt p a q ≤
      (p i).variance * ∑ q ∈ fiber A (Icc l u) b, tilt p a q := by
  let Z := ∑ q ∈ fiber A (Icc l u) b, tilt p a q
  have hp : 0 < Z := by
    unfold Z
    exact h.partPos tu hb a
  let f := sectionMass A p l u b a i
  let s := Icc (l i) (u i)
  have norm : ∑ k ∈ s, f k = Z := by
    simpa only [one_mul] using sectionSum A p l u b a i (fun _ => 1)
  have one : ∑ k ∈ s, f k / Z = ∑ k ∈ s, (p i).p k := by
    rw [← sum_div,norm,div_self hp.ne',h.coord]
  have fm : ∑ k ∈ s, Trunc.x (p i) k * (f k / Z) = 0 := by
    simp only [← mul_div_assoc,← sum_div,f,s,sectionSum,stationary m,zero_div]
  have gm := (Trunc.centered (p i)).tsum_eq
  rw [tsum_eq_sum (s := s) (fun k hk => by simp [Trunc.m1,h.outside i k hk])] at gm
  have cmp := centeredCross s _ _ (p i).mean one fm gm (fun mean =>
    tiltedComparison (A := probe A i) ((tagTU tu i).submatrix _ _) (w := bare p a i)
      (l := l) (u := u) (fun j => siteTilt (h.site j) (a j) (j=i)) (joinVec b (0 : Vec 1)) (direction r) (-log Z) 0
      s _ _ (h.positive i) (by
        intro k _
        rw [show f k = _ from sectionCount A p l u b a i k,zero_mul,add_zero,
          exp_neg,exp_log hp]
        ring) one mean)
  have v : (p i).variance = ∑ k ∈ s, ((k:ℝ) - (p i).mean)^2 * (p i).p k :=
    tsum_eq_sum fun k hk => by simp [h.outside i k hk]
  simp only [← mul_div_assoc,← sum_div,← v] at cmp
  rw [← sectionSum A p l u b a i (fun k => Trunc.x (p i) k ^ 2)]
  exact (div_le_iff₀ hp).mp cmp
end SupportBox
end Mass
