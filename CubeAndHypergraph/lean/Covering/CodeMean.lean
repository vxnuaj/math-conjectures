import Covering.CodeLift

/-! Averaging the first component of a letter split. The count is
constant for each target cell, even if the alphabet map is unbalanced. -/
noncomputable section
open Finset
namespace Cube.Code
variable {n q r k l : ℕ} [NeZero r] [NeZero q]

lemma first_eq (F : Fin q → Fin r × Fin k) (P : Cell (Fin n) q)
    (R : Cell (Fin n) r) (z : Word n r) :
    first F z P = R ↔ stars P = stars R ∧
      z ∈ face (stars R) (fun i => read R i - (F (read P i)).1) := by
  constructor
  · intro h
    have he := (first_stars F z P).symm.trans (congrArg stars h)
    refine ⟨he,onFace.mpr fun i hi => ?_⟩
    have hp : i ∉ stars P := he.symm ▸ hi
    have hi' := congrFun h i
    unfold first at hi'
    rw [← some_read hp,← some_read hi,Option.map_some,Option.some.injEq] at hi'
    exact eq_sub_iff_add_eq.mpr hi'
  rintro ⟨hs,hz⟩
  funext i
  unfold first
  by_cases hi : i ∈ stars R
  · have hp : i ∈ stars P := hs.symm ▸ hi
    rw [star.mp hi,star.mp hp]
    rfl
  have hp : i ∉ stars P := hs.symm ▸ hi
  rw [← some_read hp,← some_read hi,Option.map_some,eq_sub_iff_add_eq.mp (onFace.mp hz i hi)]

lemma translations (F : Fin q → Fin r × Fin k)
    (P : Cell (Fin n) q) {R : Cell (Fin n) r} (hr : R ∈ layer (Fin n) r l) :
    (∑ z : Word n r, if first F z P = R then 1 else 0) =
      if stars P = stars R then r^l else 0 := by
  by_cases h : stars P = stars R
  · simp_rw [first_eq,h,true_and,if_true]
    rw [sum_ite_mem,univ_inter,sum_const_nat (m := 1) (by intros; rfl)]
    rw [mul_one,faceCard,mem_layer.mp hr]
  simp [first_eq,h]

omit [NeZero r] in
lemma fixed_count {R : Cell (Fin n) r} (hr : R ∈ layer (Fin n) r l) :
    ((layer (Fin n) q l).filter fun P => stars P = stars R).card = q^(n-l) := by
  let x : Word n q := fun _ => 0
  have h : row univ x l = layer (Fin n) q l := by ext; simp
  have e := row_star_card univ x l (stars R)
    (mem_powersetCard.mpr ⟨subset_univ _,mem_layer.mp hr⟩)
  rwa [h,card_univ,Fintype.card_fin] at e

lemma count (F : Fin q → Fin r × Fin k)
    {S : Finset (Cell (Fin n) r)} (hs : S ⊆ layer (Fin n) r l) :
    ∑ z : Word n r, (restrict F z S l).card = S.card*(q^(n-l)*r^l) := by
  have h (z : Word n r) : (restrict F z S l).card =
      ∑ R ∈ S, ∑ P ∈ layer (Fin n) q l, if first F z P = R then 1 else 0 := by
    rw [sum_comm]
    rw [restrict,card_filter]
    simp
  simp_rw [h]
  rw [sum_comm]
  apply sum_const_nat
  intro R hr
  rw [sum_comm]
  simp_rw [fun P => translations F P (hs hr)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,fixed_count (hs hr),Nat.cast_id]

lemma cheap (F : Fin q → Fin r × Fin k) {p : ℝ}
    {S : Finset (Cell (Fin n) r)} (hl : l ≤ n) (hs : S ⊆ layer (Fin n) r l)
    (hp : (S.card:ℝ) ≤ p*(layer (Fin n) r l).card) :
    ∃ z, ((restrict F z S l).card:ℝ) ≤ p*(layer (Fin n) q l).card := by
  have h : (∑ z : Word n r, ((restrict F z S l).card:ℝ)) ≤
      ∑ _z : Word n r, p*(layer (Fin n) q l).card := by
    rw [← Nat.cast_sum,count F hs,sum_const,nsmul_eq_mul,card_univ]
    have e := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (q^(n-l)*r^l))
    apply le_trans _ (e.trans_eq _)
    · rw [Nat.cast_mul]
    simp only [layer_card,Fintype.card_fin,Word,Fintype.card_fun,number,Nat.cast_mul,Nat.cast_pow]
    rw [show (r:ℝ)^n = (r:ℝ)^(n-l)*r^l by rw [← pow_add,Nat.sub_add_cancel hl]]
    ring
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨z,hz⟩

end Cube.Code
