import Extension.Distance
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Layer
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n)
variable [NeZero n] [Nontrivial I] (o : Point (V I n))

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem tail_eq (a : Fin n) (b : Fin 2) (i : I) :
    residual (law I n) rank i (a,b) = 1 - (2*(a.val:ℝ)) / (2*(n:ℝ)) := by
  let l := fun j : Fin a.val => (⟨j.val,j.isLt.trans a.isLt⟩ : Fin n)
  have eq : univ.filter (fun j : Fin n => j.val < a.val) = univ.image l := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨⟨j.val,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.isLt⟩
  have inj : Injective l := fun j k h => Fin.ext (congrArg (fun a : Fin n => a.val) h)
  unfold residual
  rw [Fintype.sum_prod_type]
  simp only [rank,law_p, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_sum,←sum_filter,eq,card_image_of_injective _ inj]
  ring

def loss (j : J) := ∏ i, ((2*(n:ℝ)-2*(k j i).val-1)^2)⁻¹

theorem ratio_eq (h : Anti k) (pos : 0 < Hbox (law I n) o univ (family k)) :
    ratio (units I n) (family k) / Hbox (law I n) o univ (family k) =
      ∏ j, (1 - loss k j) := by
  unfold ratio
  rw [bridge (units I n) (fun _ _ => one_pos) o]
  refine (layer_formula k h (law I n) o pos).trans (prod_congr rfl fun j _ => ?_)
  unfold loss
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [odds,tail_eq,tail_eq,law_p,law_p]
  have less : ((k j i).val:ℝ) + 1 ≤ n := by exact_mod_cast (k j i).isLt
  have d : 0 < 2*(n:ℝ)-2*(k j i).val-1 := by linarith
  have hn : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (k j i).val]
  have e : 1 - (2*((k j i).val:ℝ))/(2*n)-1/(2*n) = (2*(n:ℝ)-2*(k j i).val-1)/(2*n) := by
    field_simp
  rw [e]
  field_simp

def small := ∀ j i, 2*(k j i).val < n

omit [DecidableEq J] [Fintype J] [Nontrivial I] in
theorem positive_lines (hs : small k) (hn : 2 ≤ n) :
    0 < Hbox (law I n) o univ (family k) := by
  refine prod_pos fun i _ => prod_pos fun z _ => sub_pos.mpr ?_
  apply lt_of_lt_of_le _ ((law I n).total i)
  apply sum_lt_sum
  · intro j _
    split <;> [exact le_rfl; exact ((law I n).pos _ _).le]
  let a : Fin n := ⟨n-1,by omega⟩
  have ha (j : J) : k j i < a := by
    have l := hs j i
    change (k j i).val < n-1;omega
  have no : ¬family k (update z i (a,0)) := by
    rintro (⟨j,h,_⟩ | ⟨⟨_,j⟩,e⟩)
    · exact (ha j).not_ge (by simpa using h i)
    have eq : k j i = a := by simpa [site] using congrArg Prod.fst (congrFun e i)
    exact (ha j).ne eq
  exact ⟨(a,0),mem_univ _,by rw [if_neg no];exact (law I n).pos _ _⟩

omit [Fintype J] [DecidableEq J] [DecidableEq I] [Nontrivial I] in
theorem loss_bounds (hs : small k) (j : J) :
    1/((2*(n:ℝ))^Fintype.card I)^2 ≤ loss k j ∧
    loss k j ≤ 1/((n:ℝ)^Fintype.card I)^2 := by
  have pn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e (a : ℝ) : 1/(a^Fintype.card I)^2 = ∏ _ : I, (a^2)⁻¹ := by
    rw [prod_const,card_univ,inv_pow,one_div,←pow_mul,←pow_mul,mul_comm 2]
  rw [e,e]
  have l (i : I) : (n:ℝ) ≤ 2*n-2*(k j i).val-1 := by
    have z : (2:ℝ)*(k j i).val+1 ≤ n := by exact_mod_cast hs j i
    linarith
  constructor
  · refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    have h := (show 0 < (n:ℝ) by positivity).trans_le (l i)
    exact inv_anti₀ (pow_pos h 2) (pow_le_pow_left₀ h.le (by linarith [Nat.cast_nonneg (α := ℝ) (k j i).val]) 2)
  refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (l i) 2)

end Layer
end Ferrers.Stab
