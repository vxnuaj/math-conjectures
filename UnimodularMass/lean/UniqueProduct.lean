import OptimalCount

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Counting
variable {n r : ℕ} {l u : Vec n} {A : Mat r n} {b : Vec r}

theorem marginalAtom (p : Fin n → Law) (i : Fin n) (k : ℤ) :
    HasSum (fun x => if x i = k then joint p x else 0) ((p i).p k) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let q : Fin n → Law := fun j => p j.succ
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff.mp
    cases i using Fin.cases with
    | zero =>
      have h : HasSum (fun t => if t = k then (p 0).p t else 0) ((p 0).p k) := by
        simpa using (hasSum_sum_of_ne_finset_zero (s := {k}) (f := fun t => if t = k then (p 0).p t else 0) (fun t ht => if_neg (by simpa using ht)))
      have t := h.mul (normalized q) (h.summable.mul_of_nonneg
        (normalized q).summable (fun i => by dsimp only; split; exact (p 0).nonneg i; exact le_rfl) (nn q))
      rw [mul_one] at t
      convert t using 1 <;> try rfl
      funext x
      simp [Function.comp,joint,Fin.prod_univ_succ,q,ite_mul]
    | succ i =>
      have h := ih q i
      have t := (p 0).prob.mul h ((p 0).prob.summable.mul_of_nonneg
        h.summable (p 0).nonneg (fun x => by dsimp only; split; exact nn _ _; exact le_rfl))
      rw [one_mul] at t
      convert t using 1 <;> try rfl
      funext x
      simp [Function.comp,joint,Fin.prod_univ_succ,q,mul_ite]

theorem jointInjective : Function.Injective (joint (n := n)) := by
  intro p q h
  funext i
  have e : (p i).p = (q i).p := by
    funext k
    have t := marginalAtom p i k
    rw [h] at t
    exact t.unique (marginalAtom q i k)
  cases hp : p i
  cases hq : q i
  rw [hp,hq] at e
  congr

theorem uniqueProjected {p q : Vec n → ℝ}
    (hp : p ∈ projected A l u b) (hq : q ∈ projected A l u b)
    (mp : IsMaxOn (Hfin (Icc l u)) (projected A l u b) p)
    (mq : IsMaxOn (Hfin (Icc l u)) (projected A l u b) q) : p = q := by
  let t : ℝ := 1/2
  have tp : 0 < t := by norm_num [t]
  have eq : t+t = 1 := by norm_num [t]
  let w := t • p + t • q
  have hw : w ∈ projected A l u b := by
    refine ⟨Dual.convexLaws _ hp.1 hq.1 tp.le tp.le eq,fun j => ?_⟩
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm _ t,
      sum_add_distrib,← mul_sum,hp.2 j,hq.2 j,← add_mul,eq,one_mul]
  by_contra ne
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have mem : x ∈ Icc l u := by
    by_contra d
    exact hx ((hp.1.off x d).trans (hq.1.off x d).symm)
  have e : t*Hfin (Icc l u) p + t*Hfin (Icc l u) q < Hfin (Icc l u) w := by
    rw [Hfin,Hfin,Hfin,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_lt_sum (fun y _ => concaveOn_negMulLog.2 (show p y ∈ Set.Ici (0:ℝ) from hp.1.nn y)
      (show q y ∈ Set.Ici (0:ℝ) from hq.1.nn y) tp.le tp.le eq)
      ⟨x,mem,strictConcaveOn_negMulLog.2 (show p x ∈ Set.Ici (0:ℝ) from hp.1.nn x)
        (show q x ∈ Set.Ici (0:ℝ) from hq.1.nn x) hx tp tp eq⟩
  unfold t at e
  linarith [show Hfin (Icc l u) w ≤ Hfin (Icc l u) p from mp hw,
    show Hfin (Icc l u) w ≤ Hfin (Icc l u) q from mq hw]

theorem anyOptimalCount (tu : A.IsTotallyUnimodular) (p : Fin n → Law)
    (hp : joint p ∈ projected A l u b)
    (mp : IsMaxOn (Hfin (Icc l u)) (projected A l u b) (joint p)) :
    let G := Hfin (Icc l u) (joint p)
    (∀ x ∈ fiber A (Icc l u) b, joint p x = exp (-G)) ∧
    1 / (√constant)^r * (exp G / √(S A p).det) ≤ ((fiber A (Icc l u) b).card:ℝ) ∧
    ((fiber A (Icc l u) b).card:ℝ) ≤ 2^r * (exp G / √(S A p).det) := by
  obtain ⟨q,G,hq,_,mq,e,h⟩ := optimalCount tu (feasible tu (baryMem hp.1 hp.2))
  have eq := jointInjective (uniqueProjected hp hq mp mq)
  subst q G
  exact h
end Mass.Counting
