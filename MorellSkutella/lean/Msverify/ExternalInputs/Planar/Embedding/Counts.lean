/- Relate counts of incident slots to the integer multiflow. -/
import Msverify.ExternalInputs.Planar.Embedding.Rotation
import Msverify.ExternalInputs.Planar.Embedding.Local
import Msverify.Shared.DAGPathExtraction
namespace Msverify.Planar
open Finset Color
variable {V A I : Type*} {u v : A → V} {t : I → V} {s : V}
  {d : I → ℤ} {f : A → ℤ} {o : A ⊕ A → ℕ}

namespace Lane
variable [Fintype A] [Fintype I] [DecidableEq V]


theorem units {X : Type*} [Fintype X] (b : X → ℤ) (hb : ∀ i, 0 ≤ b i) (P : X → Prop)
    [DecidablePred P] :
    ∑ z : Units b, (if P z.1 then (1:ℤ) else 0) = ∑ i, if P i then b i else 0 := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem input_count (u v : A → V) (t : I → V) (hf : ∀ a, 0 ≤ f a) (d : I → ℤ) (w : V) :
    ((Incoming (loc u v t (f := f) (d := d)) input w).card : ℤ) =
      ∑ a, if v a = w then f a else 0 := by
  rw [← units f hf (fun a => v a = w)]
  unfold Incoming
  rw [← sum_boole, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [loc,input]

theorem output_count (u v : A → V) (t : I → V) (hf : ∀ a, 0 ≤ f a) (hd : ∀ i, 0 ≤ d i) (w : V) :
    ((Departing (loc u v t (f := f) (d := d)) input w).card : ℤ) =
      (∑ a, if u a = w then f a else 0) + ∑ i, if t i = w then d i else 0 := by
  rw [← units f hf (fun a => u a = w),← units d hd (fun i => t i = w)]
  unfold Departing
  rw [← sum_boole,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [loc,input]

theorem demands [DecidableEq A] [DecidableEq I] (u v : A → V) (ht : Function.Injective t)
    (f : A → ℤ) (hd : ∀ i, 0 ≤ d i) (i) :
    ((univ.filter fun z : Slots f d => loc u v t z = t i ∧ mate z = z).card : ℝ) = d i := by
  suffices h : ((univ.filter fun z : Slots f d => loc u v t z = t i ∧ mate z = z).card : ℤ) =
      d i by exact_mod_cast h
  have h := units d hd (fun j => j = i)
  rw [← sum_boole,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [loc,mate,ht.eq_iff] at h ⊢
  exact h

omit [DecidableEq V] in
theorem counts [DecidableEq A] (hf : ∀ a, 0 ≤ f a) (d : I → ℤ) (e) :
    ((univ.filter fun z : Slots f d => arc z = some e).card : ℝ) = f e := by
  suffices h : ((univ.filter fun z : Slots f d => arc z = some e).card : ℤ) = f e by
    exact_mod_cast h
  have h := units f hf (fun a => a = e)
  rw [← sum_boole,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [arc] at h ⊢
  exact h

theorem balanced (h : IntegralMultiflow u v s t d f) (hd : ∀ i, 0 ≤ d i)
    (w : V) (hw : w ≠ s) :
    (Incoming (loc u v t (f := f) (d := d)) input w).card =
      (Departing (loc u v t (f := f) (d := d)) input w).card := by
  apply Int.ofNat_inj.mp
  rw [input_count u v t h.1 d w, output_count u v t h.1 hd w]
  have hb := h.2 w
  simp only [div,sum_filter,intMultiflowBalance,endpointBalance,if_neg hw,zero_sub,
    sum_neg_distrib] at hb
  simp only [eq_comm (a := w)] at hb
  omega

variable {r : V → ℕ}

theorem pos_rank (hr : ∀ e, r (u e) < r (v e))
    (h : IntegralMultiflow u v s t d f) (hd : ∀ i, 0 ≤ d i)
    (e : A) (he : 0 < f e) : r s < r (v e) := by
  classical
  induction hx : r (v e) using Nat.strong_induction_on generalizing e with
  | h n ih =>
    have h0 := (hr e).trans_eq hx
    by_cases hn : u e = s
    · rwa [hn] at h0
    have hdiv := (h.2 (u e)).trans_le (intMultiflowBalance_nonpos_of_ne_source hd hn)
    obtain ⟨a,ha,hp⟩ := exists_positive_incoming_of_outgoing u v h.1 hdiv ⟨e,rfl,he⟩
    exact (ih _ h0 a hp (congrArg r ha)).trans h0

theorem layout (R : Rotation u v o) (hr : ∀ e, r (u e) < r (v e))
    (ht : ∀ i, t i ≠ s) (h : IntegralMultiflow u v s t d f) (hd : ∀ i, 0 ≤ d i) :
    Layout (loc u v t (f := f) (d := d)) (order o) mate s r input := by
  refine ⟨(lift R t f d).distinct',invol,?_,?_,?_,?_,?_,stop_block R t,balanced h hd⟩
  · rintro (a|⟨a,i⟩|b) hi
    · exact hi.elim
    · have hf : 0 < f a := by have := i.isLt; omega
      exact fun he => (pos_rank hr h hd a hf).ne ((congrArg r he).symm)
    exact hi.elim
  · rintro (a|a|b) he <;> simp [mate] at he
    exact ht b.1
  · rintro (a|a|b) he <;> simp [mate,input] at *
  · rintro (a|a|b) he <;> simp [mate,input] at *
  · rintro (a|a|b) hin he
    · exact hr a.1
    · exact (hin trivial).elim
    exact (he rfl).elim


end Lane
end Msverify.Planar

