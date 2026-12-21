import DoubleLaw

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {n r : ℕ}
abbrev Pair (n : ℕ) := Vec n × Vec n
def halves (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  (Icc l u ×ˢ Icc l u).filter (fun q => A *ᵥ (q.1+q.2) = b+b)
def factor2 (p : Fin n → Law) (a : Param n) (t : Vec n) :=
  exp (a ⬝ᵥ (liftV t - (means p + means p)))
def W (p : Fin n → Law) (a : Param n) (q : Pair n) :=
  joint p q.1 * joint p q.2 * factor2 p a (q.1+q.2)

theorem Wnn (p : Fin n → Law) (a : Param n) (q : Pair n) : 0 ≤ W p a q :=
  mul_nonneg (mul_nonneg (nn p _) (nn p _)) (exp_pos _).le

theorem Wtilt (p : Fin n → Law) (a : Param n) (x z : Vec n) :
    W p a (x,z) = tilt p a x * tilt p a z := by
  have e : liftV (x+z) - (means p + means p) = (liftV x - means p) + (liftV z - means p) := by
    ext; simp [liftV]; ring
  simp only [W,tilt,factor2,e,dotProduct_add,exp_add]
  ring

theorem byTotals (A : Mat r n) (l u : Vec n) (b : Vec r) (f : Pair n → ℝ) :
    ∑ q ∈ halves A l u b, f q =
      ∑ t ∈ fiber A (Icc (l+l) (u+u)) (b+b), ∑ x ∈ splitSet l u t, f (x,t-x) := by
  have h (q : Pair n) (hq : q ∈ halves A l u b) :
      q.1+q.2 ∈ fiber A (Icc (l+l) (u+u)) (b+b) := by
    simp only [halves,mem_filter,mem_product,mem_Icc] at hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨add_le_add hq.1.1.1 hq.1.2.1,
      add_le_add hq.1.1.2 hq.1.2.2⟩,hq.2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun q : Pair n => q.1+q.2) h]
  apply sum_congr rfl
  intro t ht
  apply sum_bij' (fun q _ => q.1) (fun x _ => (x,t-x))
  · intro q hq
    obtain ⟨hq,e⟩ := mem_filter.mp hq
    rw [splitMem,← e,add_sub_cancel_left]
    exact mem_product.mp (mem_filter.mp hq).1
  · intro x hx
    simp only [halves,mem_filter,add_sub_cancel,(mem_filter.mp ht).2,and_true]
    exact mem_product.mpr (splitMem.mp hx)
  · intro q hq
    rw [← (mem_filter.mp hq).2,add_sub_cancel_left]
  · intros; rfl
  · intro q hq
    rw [← (mem_filter.mp hq).2,add_sub_cancel_left]

theorem byOutput (A : Mat r n) (l u : Vec n) (b : Vec r) (p : Fin n → Law) (a : Param n) :
    part A p l u b a ^ 2 =
    ∑ t ∈ fiber A (Icc (l+l) (u+u)) (b+b),
      (∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x)) * factor2 p a t := by
  have e : sums l u ⊆ Icc (l+l) (u+u) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    simp only [mem_product,mem_Icc] at hq
    exact mem_Icc.mpr ⟨add_le_add hq.1.1 hq.2.1,add_le_add hq.1.2 hq.2.2⟩
  let s := fiber A (Icc l u) b
  rw [part,sq,sum_mul_sum,← sum_product', ← sum_fiberwise_of_maps_to (s := s ×ˢ s)
    (t := Icc (l+l) (u+u)) (g := fun q : Pair n => q.1+q.2) (by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_product.mp hq
      exact e (mem_image.mpr ⟨q,mem_product.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1⟩,rfl⟩))]
  conv_rhs => rw [fiber,sum_filter]
  apply sum_congr rfl
  intro t _
  let w := fun i => (p i).p
  have E := pairGroup A l u w b b t
  have g : count A (l ⊔ (t-u)) (t-(l ⊔ (t-u))) (pairWeight w t) b =
      ∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x) := by
    simp only [count,wt,pairWeight,prod_mul_distrib]; rfl
  rw [g] at E
  have E' := congrArg (fun z => z * factor2 p a t) E
  simp only [ite_mul,zero_mul,sum_mul] at E'
  simp only [sum_mul]
  refine Eq.trans ?_ E'
  apply sum_congr rfl
  intro q hq
  rw [← (mem_filter.mp hq).2]
  exact (Wtilt p a q.1 q.2).symm

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u)
include h

theorem pairMoment (A : Mat r n) (b : Vec r) (a : Param n) (g : Vec n → ℝ) :
    ∑ q ∈ halves A l u b, g (q.1+q.2) * W p a q =
    ∑ t ∈ fiber A (Icc (l+l) (u+u)) (b+b), g t * tilt h.doubled a t := by
  rw [byTotals]
  apply sum_congr rfl
  intro t _
  have e : means h.doubled = means p + means p := funext h.doubleMean
  simp only [W,add_sub_cancel,tilt,e,h.jointDouble,sum_mul,mul_sum,factor2]

theorem pairNorm (A : Mat r n) (b : Vec r) (a : Param n) :
    ∑ q ∈ halves A l u b, W p a q = part A h.doubled (l+l) (u+u) (b+b) a := by
  simpa only [one_mul,part] using h.pairMoment A b a (fun _ => 1)

variable {a : Param n}
theorem pairCentered
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (i : Fin n) :
    ∑ q ∈ halves A l u b, (Trunc.x (p i) (q.1 i) + Trunc.x (p i) (q.2 i)) * W p a q = 0 := by
  have e := h.pairMoment A b a (fun t => Trunc.x (h.doubled i) (t i))
  rw [stationary m i] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro q _
  simp only [Trunc.x,h.doubleMean,Pi.add_apply,Int.cast_add]
  ring
end SupportBox

theorem swapSum (A : Mat r n) (l u : Vec n) (b : Vec r) (p : Fin n → Law)
    (a : Param n) (f : Vec n → ℝ) :
    ∑ q ∈ halves A l u b, f q.1 * W p a q =
    ∑ q ∈ halves A l u b, f q.2 * W p a q := by
  have e (q : Pair n) (hq : q ∈ halves A l u b) : q.swap ∈ halves A l u b := by
    simp only [halves,mem_filter,mem_product] at *
    exact ⟨hq.1.symm,by rw [Prod.fst_swap,Prod.snd_swap,add_comm]; exact hq.2⟩
  apply sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) e e (by simp) (by simp)
  intro q _
  simp [W,add_comm,mul_comm]

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h
theorem halfCentered
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (i : Fin n) :
    ∑ q ∈ halves A l u b, Trunc.x (p i) (q.1 i) * W p a q = 0 := by
  have e := h.pairCentered m i
  simp only [add_mul,sum_add_distrib] at e
  linarith [swapSum A l u b p a (fun x => Trunc.x (p i) (x i))]
end SupportBox
end Mass
