import Covering.Boxes
import Covering.AllFlats

/-! A binary quadratic flat on ternary points. The trace size is a
specialization of the weight enumerator of the space of directions. -/
open Finset
noncomputable section
namespace Polar
variable {d : ℕ} {A : Finset (V d)}

lemma Flat.nonneg (h : Flat A) : ∀ u, 0 ≤ bias A u := by
  have hc := extremal.mpr h
  cases d with
  | zero =>
    intro u
    have hu : u = 0 := Subsingleton.elim _ _
    rw [hu]; simp [bias,D,sgn,q,B]
  | succ d => exact bias_nn hc.1 h.card

lemma Flat.full_sign (h : Flat A) {x : V d} (hx : x ∈ A) {u : V d}
    (hu : u ∈ move A x) : bias A u = (2:ℤ)^d := by
  have hh (z) (hz : z ∈ A) : D z u = 1 := by
    have he : z + u ∈ A := by
      have := h.close z hz _ (mt.mp hu) _ hx
      rwa [add_assoc,undo] at this
    have eq := (comp_iff z u).mpr
      ((point.mp (h.singular he)).trans (point.mp (h.singular hz)).symm)
    rw [D,eq,double]; simp [sgn]
  rw [bias,sum_congr rfl hh,sum_const,h.card,nsmul_eq_mul]
  simp

theorem Flat.spectrum (h : Flat A) {x : V d} (hx : x ∈ A) (u : V d) :
    bias A u = if u ∈ move A x then (2:ℤ)^d else 0 := by
  have le (u : V d) : (if u ∈ move A x then (2:ℤ)^d else 0) ≤ bias A u := by
    split
    next hu => exact (h.full_sign hx hu).ge
    exact h.nonneg _
  refine le_antisymm ?_ (le _)
  by_contra! he
  have hs := sum_lt_sum (s := univ) (fun i _ => le i) ⟨u,mem_univ _,he⟩
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,move_size,bias_total h.singular,h.card] at hs
  exact lt_irrefl _ hs

namespace Ternary

def trace (A : Finset (V d)) := (univ : Finset (Word d)).filter (fun x => embed x ∈ A)

def zeroes (u : V d) := univ.filter fun i => u i = 0

lemma sgn_sum {I : Type} (s : Finset I) (f : I → F) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,sgn_add,ih]

def localD (a b : Plane) := sgn (b.1*b.2+(a.1*b.2+a.2*b.1))

lemma local_sum (b : Plane) : ∑ i : Fin 3, localD (code i) b = if b = 0 then 3 else 1 :=
  (by decide +kernel : ∀ b : Plane, ∑ i : Fin 3, localD (code i) b = if b = 0 then 3 else 1) b

lemma restrict_sum (u : V d) :
    ∑ x : Word d, D (embed x) u = 3^(zeroes u).card := by
  have hh (x : Word d) : D (embed x) u = ∏ i, localD (code (x i)) (u i) := by
    rw [D,q,B,← sum_add_distrib,sgn_sum]
    rfl
  rw [sum_congr rfl (fun x _ => hh x),← Fintype.prod_sum (fun i z => localD (code z) (u i))]
  simp only [local_sum,prod_ite,prod_const,one_pow,mul_one,zeroes]

theorem trace_formula (h : Flat A) {x : V d} (hx : x ∈ A) :
    2^d * (trace A).card = ∑ u ∈ move A x, 3^(zeroes u).card := by
  have he : (∑ z : Word d, ∑ u, bias A u * D (embed z) u) =
      (trace A).card * (Fintype.card (V d):ℤ) := by
    simp only [invert,trace,card_filter,Nat.cast_sum,sum_mul]
    refine sum_congr rfl (fun z _ => ?_)
    split <;> simp
  rw [sum_comm] at he
  simp_rw [← mul_sum,restrict_sum,h.spectrum hx,ite_mul,zero_mul] at he
  rw [sum_ite_mem,univ_inter,← mul_sum,size_V] at he
  push_cast at he
  suffices (2:ℤ)^d * (trace A).card = ∑ u ∈ move A x, (3:ℤ)^(zeroes u).card by
    exact_mod_cast this
  apply mul_left_cancel₀ (show (2:ℤ)^d ≠ 0 by positivity)
  rw [he]; ring

end Ternary
end Polar
