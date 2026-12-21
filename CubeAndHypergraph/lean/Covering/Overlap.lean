import Covering.Template
import Covering.Uniform
/-! The values of one symmetric kernel on two intersecting sets of iid
coordinates have nonnegative covariance. All laws used here are finite. -/
open Finset
noncomputable section
namespace Covers.Law
variable {T U : Type} [Fintype T] [Fintype U]

lemma rev_sq (P : Law T) (f : T → ℝ) :
    (P.avg f)^2 ≤ P.avg fun x => (f x)^2 := by
  have h := P.nn (f := fun x => (f x)^2 - 2*P.avg f*f x + (P.avg f)^2)
    fun x => by nlinarith [sq_nonneg (f x - P.avg f)]
  rw [P.add,P.sub,P.smul,P.const] at h
  linarith

lemma exchange (P : Law T) (Q : Law U) (f : T → U → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg fun x => f x y) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm ..

variable [Nonempty T] [Nonempty U]
lemma flat_pair (f : T × U → ℝ) :
    (flat (T × U)).avg f = (flat T).avg fun x => (flat U).avg fun y => f (x,y) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp [flat,Fintype.card_prod, mul_assoc,mul_comm]

lemma flat_perm (σ : Equiv.Perm T) (f : T → ℝ) :
    (flat T).avg f = (flat T).avg fun x => f (σ x) :=
  Fintype.sum_equiv σ.symm _ _ (fun x => by simp [flat])
end Covers.Law

namespace Covers.Lower
open Classical Law
variable {W C : Type} [Fintype W] [DecidableEq W] [Fintype C] [Nonempty C]

def splice (s : Finset W) (g u : W → C) (i : W) := if i ∈ s then g i else u i

lemma refresh (s : Finset W) (f : (W → C) → ℝ) :
    (flat _).avg f =
      (flat _).avg fun g => (flat _).avg fun u => f (splice s g u) := by
  let flip : ((W → C) × (W → C)) → ((W → C) × (W → C)) :=
      fun p => (splice s p.1 p.2,splice s p.2 p.1)
  have inv : Function.Involutive flip := by
    intro p
    apply Prod.ext <;> funext x <;> by_cases h : x ∈ s <;> simp [flip,splice,h]
  have e := flat_perm (inv.toPerm) (fun p => f p.1)
  rw [flat_pair,flat_pair] at e
  simp only [const] at e
  exact e

lemma same_mean {a b : Finset W} (h : a.card = b.card) (F : Multiset C → ℝ) :
    (flat (W → C)).avg (fun g => F (a.val.map g)) =
    (flat (W → C)).avg (fun g => F (b.val.map g)) := by
  obtain ⟨σ,hσ⟩ := permute a b h
  rw [← hσ]
  simp only [Multiset.map_map]
  exact flat_perm (σ.symm.arrowCongr (Equiv.refl C)) _

omit [Fintype W] [Fintype C] [Nonempty C] in
lemma split_edge (a b : Finset W) (g u : W → C) :
    a.val.map (splice b g u) = (a \ b).val.map u + (a ∩ b).val.map g := by
  have d : Disjoint (a \ b) (a ∩ b) := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have e : a.val = (a \ b).val + (a ∩ b).val :=
    congrArg Finset.val ((disjUnion_eq_union _ _ d).trans (sdiff_union_inter _ _)).symm
  rw [e,Multiset.map_add]
  congr 1
  · exact Multiset.map_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  · exact Multiset.map_congr rfl fun i hi => if_pos (mem_inter.mp hi).2

theorem overlap {a b : Finset W} (h : a.card = b.card) (F : Multiset C → ℝ) :
    ((flat (W → C)).avg (fun g => F (a.val.map g)))^2 ≤
      (flat (W → C)).avg fun g => F (a.val.map g) * F (b.val.map g) := by
  let Q := flat (W → C)
  let H (g : W → C) := Q.avg fun u => F (a.val.map (splice b g u))
  have symm (g : W → C) :
      Q.avg (fun u => F (b.val.map (splice a g u))) = H g := by
    have hb : (b \ a).card = (a \ b).card := by
      have ha := card_sdiff_add_card_inter a b
      have hb := card_sdiff_add_card_inter b a
      rw [inter_comm b] at hb
      omega
    simp only [H,split_edge,inter_comm b a]
    exact same_mean hb (fun x => F (x + (a ∩ b).val.map g))
  have keep (g u : W → C) : H (splice b g u) = H g := by
    apply Q.congr
    intro v
    have e : splice b (splice b g u) v = splice b g v := by
      funext i
      by_cases hi : i ∈ b <;> simp [splice,hi]
    rw [e]
  have step : Q.avg (fun g => F (a.val.map g)*F (b.val.map g)) =
      Q.avg (fun g => F (a.val.map g)*H g) := by
    rw [refresh a]
    apply Q.congr
    intro g
    have fix (u : W → C) : a.val.map (splice a g u) = a.val.map g :=
      Multiset.map_congr rfl fun i hi => if_pos hi
    simp only [fix]
    rw [Q.smul,symm]
  have step' : Q.avg (fun g => F (a.val.map g)*H g) = Q.avg (fun g => H g^2) := by
    rw [refresh b]
    refine Q.congr fun g => ?_
    simp only [keep]
    rw [Q.mul,pow_two]
  rw [step,step', refresh b (fun g => F (a.val.map g))]
  exact Q.rev_sq H

end Covers.Lower
