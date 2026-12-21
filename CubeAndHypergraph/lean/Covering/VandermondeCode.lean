import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Covering.Syndrome

/-! The Vandermonde parity checks only need to distinguish the colors,
so products of finite fields of sufficient order suffice. -/
noncomputable section
open Finset
namespace Cube.Code
variable {n s k L : ℕ}

lemma field (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = k) (hs : s ≤ k)
    (f : Fin n → Fin s) (m : ℕ) : available f m k := by
  let e : Fin k ≃ K := (Fintype.equivFinOfCardEq hk).symm
  let g : (Fin m → K) ≃ Fin (k^m) := Fintype.equivFinOfCardEq (by simp [hk])
  let t := fun i => e (Fin.castLE hs (f i))
  let C := fun x : Word n k => fun j : Fin m => ∑ i, e (x i)*t i^(j:ℕ)
  refine ⟨fun x => g (C x),?_⟩
  intro D hd hf x y h eq
  let a : Fin m ≃ ↥D := (equivFinOfCardEq hd).symm
  have inj : Function.Injective (fun i => t (a i)) := by
    intro i j hij
    apply a.injective
    apply Subtype.ext
    apply hf (a i).property (a j).property
    exact Fin.ext (congrArg (fun x : Fin k => x.val) (e.injective hij))
  let V := fun i => e (x i) - e (y i)
  have hv (j : Fin m) : (∑ i, V (a i)*t (a i)^(j:ℕ)) = 0 := by
    rw [Fintype.sum_equiv a _ (fun i => V i.val*t i.val^(j:ℕ)) (fun _ => rfl)]
    rw [← sum_subtype D (fun i => Iff.rfl) (fun i => V i*t i^(j:ℕ)),
      sum_subset (subset_univ D) (fun i _ hi => by simp [V,h i hi])]
    simp only [V,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (g.injective eq) j)
  have he := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun i => V (a i)) inj hv
  funext i
  by_cases hi : i ∈ D
  · obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
    have h0 : V (a j) = 0 := congrFun he j
    rw [hj] at h0
    exact e.injective (sub_eq_zero.mp h0)
  exact h i hi

theorem power (hL : 0 < L) (hs : s ≤ 2^L) (f : Fin n → Fin s) (m b : ℕ)
    (hb : 0 < b) : available f m (b^L) := by
  classical
  induction b using Nat.recOnMul with
  | zero => omega
  | one => rw [one_pow]; exact unit f m
  | prime p hp =>
    haveI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite (GaloisField p L)
    have h : Fintype.card (GaloisField p L) = p^L := by
      rw [← Nat.card_eq_fintype_card,GaloisField.card p L hL.ne']
    exact field _ h (hs.trans (Nat.pow_le_pow_left hp.two_le _)) f m
  | mul a b ha hb' =>
    rw [mul_pow]
    exact product (ha (Nat.pos_of_mul_pos_right hb)) (hb' (Nat.pos_of_mul_pos_left hb))

end Cube.Code
