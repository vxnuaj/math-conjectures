import PenaltyDual
noncomputable section
open Finset Real
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {p : Fin m → α → ℝ} {X : Fin m → α → Param n}

def deviation (p : Fin m → α → ℝ) (X : Fin m → α → Param n) (y : Fin m → α) :=
  total X y - ∑ j, mean (p j) (X j)

omit [DecidableEq α] [Nonempty α] in
theorem l1 (hn : 0 < n) {q : (Fin m → α) → ℝ} (hq : OnSet univ q)
    (Y : (Fin m → α) → Param n) (h : cost q (fun y => len (Y y)) ≤ radiusSq n) :
    ∑ y, q y * ∑ i, |Y y i| ≤ 3*(n:ℝ)^2 := by
  have e (x : Param n) : 6*n*∑ i, |x i| ≤ len x + radiusSq n := by
    have l := sum_le_sum (s := univ) (f := fun i => 6*n*|x i|)
      (g := fun i => (x i)^2 + 9*(n:ℝ)^2)
      (fun i _ => by nlinarith [sq_nonneg (|x i| - 3*n),sq_abs (x i)])
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
    rw [lenSum,radiusSq]
    linarith only [l]
  have a := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (e (Y y)) (hq.nn y))
  simp only [mul_left_comm (q _) (6*n),mul_add,sum_add_distrib,← mul_sum,← sum_mul,
    hq.norm,one_mul] at a
  apply le_of_mul_le_mul_left _ (show 0 < 6*(n:ℝ) by positivity)
  unfold cost at h
  unfold radiusSq at h a
  linarith only [h,a]

/-- Arbitrary prescribed finite slot laws with observables in coordinate intervals
of length one. The same coupling realizes every law, both discrepancy bounds
and the joint entropy guarantee. -/
theorem couple (hn : 0 < n) (hp : ∀ j, OnSet univ (p j)) (w : ∀ j, width (X j)) :
    ∃ q : (Fin m → α) → ℝ, OnSet univ q ∧
      (∀ j, Info.push univ q (fun x => x j) = p j) ∧
      (∑ x, q x * len (deviation p X x) ≤ 9*(n:ℝ)^3) ∧
      (∑ x, q x * ∑ i, |deviation p X x i| ≤ 3*(n:ℝ)^2) ∧
      (∑ j, Hfin univ (p j)) ≤ Hfin univ q + bonus n m := by
  let Y := fun j => centered (p j) (X j)
  have e : loss Y = fun y => len (deviation p X y) := by
    funext y
    simp only [loss,total,Y,centered,sum_sub_distrib,deviation]
  have a (g : Fin m → α → ℝ) (μ : ℝ) (h : 0 ≤ μ) :
      ((∑ j, Hfin univ (p j)) - bonus n m) + Assignment.target (fun _ => univ) p g -
        μ*radiusSq n ≤ log (∑ x, pay g (loss Y) μ x) := by
    have k := lowerSum hn hp (X := Y) (fun j => centeredMean (hp j) _) (fun j => widthCenter
      (w j) _) g h
    unfold baseline Assignment.entropy at k
    linarith only [k]
  obtain ⟨q,hq,hm,hd,ht⟩ := constrained hp a
  rw [e] at hd
  exact ⟨q,hq,hm,hd,l1 hn hq (deviation p X) hd,sub_le_iff_le_add.mp ht⟩
end Mass.Bridge
