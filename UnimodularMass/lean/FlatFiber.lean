import Prescribed

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r} {T : Finset (Vec n)}

/-- The sharper form of the original display with the supremum and a common law. -/
theorem sharpLocal (tu : A.IsTotallyUnimodular) (p : Fin n → Law) (b : Vec r)
    (hb : Central A p b) :
    1 / (√constant)^r / √(S A p).det ≤ mass A p b ∧
    mass A p b ≤ (⨆ y, mass A p y) ∧
    (⨆ y, mass A p y) ≤ 2^r / √(S A p).det ∧
    ∃ q : Vec n → ℝ, Witness A p b q ∧ MarginalOrder p q ∧
      ∃ d : ℝ, HasSum (fun x => q x * log (q x / joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ (log (S A p).det + r * log constant)/2 := by
  have up := upperSharp tu p
  exact ⟨centralSharp tu p b hb,le_ciSup (show BddAbove (Set.range (mass A p)) from
    ⟨_,by rintro _ ⟨y,rfl⟩; exact up y⟩) b,ciSup_le up,convexLocal tu p b hb⟩

namespace Counting

theorem forced {q : Vec n → ℝ} (h : q ∈ candidates T p)
    (ends : ∀ x ∈ T, joint p x = 0 → ∃ i,
      (0 < Trunc.x (p i) (x i) ∧ ∀ y ∈ T, 0 ≤ Trunc.x (p i) (y i)) ∨
      (Trunc.x (p i) (x i) < 0 ∧ ∀ y ∈ T, Trunc.x (p i) (y i) ≤ 0)) :
    ∀ x ∈ T, q x ≠ 0 → joint p x ≠ 0 := by
  have Q : OnSet T q := h.1
  intro x hx e z
  obtain ⟨i,r⟩ := ends x hx z
  have m : ∑ y ∈ T, Trunc.x (p i) (y i) * q y = 0 := Set.mem_iInter.mp h.2 i
  have xp := (Q.nn x).lt_of_ne e.symm
  rcases r with ⟨g,f⟩|⟨g,f⟩
  · exact (sum_pos' (fun y hy => mul_nonneg (f _ hy) (Q.nn y))
      ⟨x,hx,mul_pos g xp⟩).ne' m
  have H : 0 < ∑ y ∈ T, -(Trunc.x (p i) (y i) * q y) :=
    sum_pos' (fun y hy => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (f _ hy) (Q.nn y)))
      ⟨x,hx,neg_pos.mpr (mul_neg_of_neg_of_pos g xp)⟩
  simp [sum_neg_distrib,m] at H

theorem flatCount (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (sub : ∀ x ∈ T, A *ᵥ x = b) (inc : ∀ x, A *ᵥ x = b → joint p x ≠ 0 → x ∈ T)
    (G : ℝ) (flat : ∀ x ∈ T, joint p x = exp (-G)) :
    1 / (√constant)^r * (exp G / √(S A p).det) ≤ (T.card:ℝ) ∧
      (T.card:ℝ) ≤ 2^r * (exp G / √(S A p).det) := by
  have eq : mass A p b = T.card * exp (-G) := by
    let f := fun x => if A *ᵥ x = b then joint p x else 0
    have off (x) (hx : x ∉ T) : f x = 0 := by
      unfold f
      split
      · rename_i e; exact Classical.byContradiction fun z => hx (inc _ e z)
      rfl
    change ∑' x, f x = _
    rw [tsum_eq_sum off,sum_congr rfl (g := fun _ => exp (-G)) (fun x hx => by
      rw [show f x = joint p x from if_pos (sub _ hx),flat _ hx]),sum_const,nsmul_eq_mul]
  have e : mass A p b * exp G = T.card := by rw [eq,exp_neg,mul_assoc,inv_mul_cancel₀
    (exp_pos G).ne',mul_one]
  rw [← e]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (centralSharp tu p b hb) (exp_pos _).le)
    ring
  · exact (mul_le_mul_of_nonneg_right (upperSharp tu p b) (exp_pos G).le).trans_eq (by ring)

/-- The log partition identity for a uniform fiber at the minimizing output tilt. -/
theorem tiltCount (tu : A.IsTotallyUnimodular) {l u : Vec n} (c : Center A l u b) :
    ∃ (p : Fin n → Law) (G : ℝ), SupportBox p l u ∧ Central A p b ∧
      Hfin (Icc l u) (joint p) = G ∧
      (∀ x ∈ fiber A (Icc l u) b, joint p x = exp (-G)) ∧
      1 / (√constant)^r * (exp G / √(S A p).det) ≤ ((fiber A (Icc l u) b).card:ℝ) ∧
      ((fiber A (Icc l u) b).card:ℝ) ≤ 2^r * (exp G / √(S A p).det) := by
  have s (i : Fin n) : Site (fun _ => 1) (l i) (u i) :=
    ⟨by intros; norm_num,by intros; norm_num⟩
  let w := fun (_ : Fin n) (_ : ℤ) => (1:ℝ)
  obtain ⟨a,m⟩ := opt (w := w) c s
  obtain ⟨p,Z,pos,h,e⟩ := tiltProduct (A := A) s (centerLe c) b a
  have EQ (x) (hx : x ∈ Icc l u) : joint p x = exp (out A b a x) / Z := by
    rw [eq_div_iff pos.ne',← e x hx]; simp [raw,wt]
  have cen : Central A p b := by
    funext j
    have t := stat m j
    have zero : ∑ x ∈ Icc l u, (((A *ᵥ x) j:ℝ) - b j) * joint p x = 0 := by
      apply (mul_left_inj' pos.ne').mp
      rw [sum_mul,zero_mul,← t]
      exact sum_congr rfl fun x hx => by rw [e x hx,mul_assoc]
    have eq (x) : ((A *ᵥ x) j:ℝ) = ∑ i, liftA A j i * (x i:ℝ) := by simp [mulVec,dotProduct,liftA]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,h.norm,mul_one,eq,sum_mul,mul_assoc] at zero
    rw [sum_comm] at zero
    rw [← sub_eq_zero]
    refine Eq.trans ?_ zero
    apply congrArg (fun t : ℝ => t - (b j:ℝ))
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,h.single i (fun z => (z:ℝ))]
    rfl
  have flat (x) (hx : x ∈ fiber A (Icc l u) b) : joint p x = exp (-log Z) := by
    rw [EQ x (mem_filter.mp hx).1,out,(mem_filter.mp hx).2,sub_self,dotProduct_zero,
      exp_zero,one_div,exp_neg,exp_log pos]
  refine ⟨p,log Z,h,cen,?_,flat,flatCount tu cen (fun x hx => (mem_filter.mp hx).2)
    (fun x hx nx => mem_filter.mpr ⟨Classical.byContradiction (fun g => nx (h.zeroOutside x g)),hx⟩)
    _ flat⟩
  have P : OnSet (Icc l u) (joint p) := ⟨nn p,h.zeroOutside,h.norm⟩
  have M : meanOutput A (Icc l u) (joint p) b := by
    intro j
    rw [← show (liftA A *ᵥ means p) j = (b j:ℝ) from congrFun cen j]
    have eq (x) : ((A *ᵥ x) j:ℝ) = ∑ i, liftA A j i * (x i:ℝ) := by simp [mulVec,dotProduct,liftA]
    simp only [eq,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,h.single i (fun z => (z:ℝ))]
    rfl
  have E (x) (hx : x ∈ Icc l u) : -joint p x * log (joint p x) =
      log Z * joint p x - joint p x * out A b a x := by
    rw [EQ x hx,log_div (exp_pos _).ne' pos.ne',log_exp]; ring
  rw [Hfin,sum_congr rfl E,sum_sub_distrib,← mul_sum,h.norm,Dual.cancelTilt P M,mul_one,sub_zero]

end Counting
end Mass
