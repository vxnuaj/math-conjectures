import Covering.CodeMean
import Covering.LightSet

/-! Choosing the least costly syndrome classes gives the exact product
of the two fractions as an upper bound. -/
noncomputable section
open Finset
namespace Cube.Code
variable {n s q r k d l u v : ℕ}

lemma light_preimage {X Y : Type} [Fintype Y] [DecidableEq Y] (g : X → Y) (A : Finset X)
    (hv : v ≤ Fintype.card Y) :
    ∃ T : Finset Y, T.card = v ∧
      (Fintype.card Y:ℝ)*((A.filter fun x => g x ∈ T).card:ℝ) ≤ v*(A.card:ℝ) := by
  let w := fun y => ((A.filter fun x => g x = y).card:ℝ)
  have aux (B : Finset Y) :
      ∑ y ∈ B, w y = ((A.filter fun x => g x ∈ B).card:ℝ) := by
    have h : ∀ x ∈ A.filter (fun x => g x ∈ B), g x ∈ B := fun _ h => (mem_filter.mp h).2
    rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    unfold w
    congr 2
    ext x
    simp only [mem_filter]
    grind
  obtain ⟨T,_,ht,h⟩ := Covers.Alter.light w univ (by simpa using hv)
  refine ⟨T,ht,?_⟩
  rw [aux,aux,card_univ] at h
  simpa using h

variable [NeZero r] [NeZero q] [NeZero k]

theorem good {p : ℝ} (hl : l ≤ n) (h : r*k ≤ q)
    (ha : affordable (Fin n) r d l u p)
    {f : Fin n → Fin s} (hc : available f (d-l) k) (hv : v ≤ k^(d-l)) :
    ∃ S ⊆ layer (Fin n) q l,
      (∀ D : Finset (Fin n), D.card = d → Set.InjOn f ↑D → ∀ x : Word n q,
        u*v ≤ (S ∩ row D x l).card) ∧
      (S.card:ℝ) ≤ p*v/(k:ℝ)^(d-l)*(layer (Fin n) q l).card := by
  obtain ⟨F,hF⟩ := Alphabet.surjection h
  obtain ⟨C,hC⟩ := hc
  obtain ⟨R,hR,hr,he⟩ := ha
  obtain ⟨z,hz⟩ := cheap F hl hR he
  obtain ⟨T,hT,ht⟩ := light_preimage (fun P => C (second F P)) (restrict F z R l)
    (by simpa using hv)
  refine ⟨select F z R l C T,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · rw [← hT]
    exact lift_hits hF z hr hC T
  have kp : 0 < k := NeZero.pos _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  rw [Fintype.card_fin,Nat.cast_pow] at ht
  apply ht.trans
  exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans_eq (by ring)

end Cube.Code
