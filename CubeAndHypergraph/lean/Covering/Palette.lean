import Covering.Crossing
import Covering.Host
import Covering.Rows

/-! Sampling subsets of a finite palette. The cost is counted after
pullback to the ambient coordinates. No independence between different
pullbacks of the same color set is needed. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube.Palette

variable {X Y C I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I] {e p : ℝ} {K d l M : ℕ}

lemma fail_mark (U : Finset X) (hp : 0 ≤ p) (hu : (1+e)*p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    risk (fun _ : X => (1+e)*p) (fun s => ((U.filter fun x => s x).card:ℝ) < p*U.card) ≤
      exp (-(e^2*(p*U.card)/8)) := by
  let w := fun x => if x ∈ U then (1:ℝ) else 0
  apply chernoff _ w (fun _ => ⟨by positivity,hu⟩)
    (fun _ => by unfold w; split <;> simp) he he' (by positivity)
  · rw [mean,← sum_mul]
    unfold w
    rw [← sum_filter,show univ.filter (fun x => x ∈ U) = U by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]
    exact le_of_eq (by ring)
  intro s _ hs
  apply le_trans _ hs.le
  rw [value,← sum_filter]
  unfold w
  rw [← sum_filter,show ((univ.filter fun x => s x).filter fun x => x ∈ U) =
    U.filter (fun x => s x) by ext; simp [and_comm],sum_const,nsmul_eq_mul,mul_one]

omit [Fintype I] [DecidableEq I] in
lemma cheap_mark (U : Y → Finset X) (hU : ∀ y, (U y).card = K)
    (V : Finset I) (f : I → X) (hp : 0 ≤ p) (hu : (1+e)*p ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hf : Fintype.card Y * exp (-(e^2*(p*K)/8)) ≤ e) :
    ∃ s : X → Bool, (∀ y, p*K ≤ (((U y).filter (fun x => s x)).card:ℝ)) ∧
      ((V.filter (fun i => s (f i))).card:ℝ) ≤ (1+3*e)*p*V.card := by
  let g := fun _ : X => (1+e)*p
  let cost := fun s : X → Bool => ((V.filter (fun i => s (f i))).card:ℝ)
  let P := fun y (s : X → Bool) => (((U y).filter fun x => s x).card:ℝ) < p*K
  have hb : ∑ y, risk g (P y) ≤ e := by
    apply le_trans _ hf
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro y _
    simpa only [hU] using fail_mark (U y) hp hu he (by linarith)
  have hc : ∑ s, mass g s * cost s ≤ (1-e)*((1+3*e)*p*V.card) := by
    rw [show (∑ s, mass g s * cost s) = _ from filter_mean g V f]
    unfold g
    rw [sum_const,nsmul_eq_mul,mul_comm (V.card:ℝ),← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  obtain ⟨s,_,hs,hh⟩ := Covers.Sample.choose g (fun _ => ⟨by unfold g; positivity,hu⟩)
    P cost (fun _ => Nat.cast_nonneg _) (by linarith : e < 1) (by positivity) hb hc
  exact ⟨s,fun y => le_of_not_gt (hs y),hh⟩

def repeatAt (f : I → C) (A : Finset I) := ¬Set.InjOn f ↑A

lemma few_repeat (D : Finset (Finset I)) 
    (hl : ∀ A ∈ D, M*A.card^2 ≤ Fintype.card C) (hc : 0 < Fintype.card C) :
    ∃ f : I → C, M*(D.filter (repeatAt f)).card ≤ 2*D.card := by
  have ht : ∀ a ∈ D.image val, a.Nodup ∧ M*a.card^2 ≤ Fintype.card C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    exact ⟨A.nodup,by rw [card_val]; exact hl _ hA⟩
  obtain ⟨f,hf⟩ := Covers.cheapColor M _ ht hc
  rw [sum_image val_injective.injOn,card_image_of_injective _ val_injective] at hf
  refine ⟨f,le_trans ?_ hf⟩
  rw [mul_comm,← sum_const_nat (s := D.filter (repeatAt f)) (f := fun _ => M)
    (by intros; rfl),sum_filter]
  apply sum_le_sum
  intro A _
  split
  next h =>
    have he : (A.image f).card < A.card := lt_of_le_of_ne card_image_le
      (fun e => h (card_image_iff.mp e))
    unfold Covers.weight
    apply Nat.le_pow
    rw [Covers.defect,Multiset.card_map,card_val,Multiset.toFinset_map]
    simpa using he
  exact Nat.zero_le _

end Cube.Palette