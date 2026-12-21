import SmallCaps.GridMoment

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def side (d : Vec n) (i : Fin n) (t : ℝ) :=
  ∏ j ∈ univ.erase i, cos (d j*t)

theorem side_prod (d : Vec n) (i : Fin n) (t : ℝ) :
    cos (d i*t)*side d i t = cubeCos d t := by
  rw [QI.signed_prod]
  exact mul_prod_erase univ (fun j => cos (d j*t)) (mem_univ i)

theorem side_bound (hi : i ∈ rest β) (ht : t ∈ arc) :
    |side (coeffs β) i t| ≤ cos t^count β := by
  have hh : core β ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact (rest_mem.mp hi) (core_mem.mp hj),mem_univ _⟩
  change |phase β (univ.erase i) t| ≤ _
  have he : phase β (univ.erase i \ core β) t*phase β (core β) t =
      phase β (univ.erase i) t := prod_sdiff hh
  rw [← he,phase_core,abs_mul,abs_of_pos (pow_pos (cos_pos ht) _)]
  exact mul_le_of_le_one_left (pow_nonneg (cos_pos ht).le _) (phase_le _ _ _)

theorem sine_coeff (d : Vec n) (i : Fin n) (t : ℝ) :
    coeff (fun x => sin (lin d x*t)) i = sin (d i*t)*side d i t := by
  let w : Vec n := fun j => if j=i then -(π/2) else 0
  have h (x : Cube n) : cos (lin d x*t+lin w x) = sin (lin d x*t)*X x i := by
    have he : lin w x = -(π/2)*X x i := by simp [lin,w,ite_mul]
    rw [he]
    unfold X
    split <;> simp [cos_add,cos_pi_div_two,sin_pi_div_two]
  rw [coeff,← show (fun x => cos (lin d x*t+lin w x)) =
    (fun x => sin (lin d x*t)*X x i) from funext h,← QI.shifted_E,QI.shifted,
    ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [w,cos_add]
  apply prod_congr rfl
  intro j hj
  simp [w,(mem_erase.mp hj).1]

def signedTerm (β : Fin n → ℕ) (i : Fin n) (t : ℝ) :=
  sin (β i*t)*side (coeffs β) i t - β i*(sin t*cubeCos (coeffs β) t/cos t)

theorem term_zero (hi : i ∈ core β) (ht : t ∈ arc) : signedTerm β i t = 0 := by
  rw [signedTerm,← side_prod _ i,show coeffs β i = 1 by simp [coeffs,core_mem.mp hi],core_mem.mp hi]
  have := cos_pos ht
  push_cast
  field_simp
  ring

theorem term_bound (hk : 1 ≤ count β) (hi : i ∈ rest β) (ht : t ∈ arc) :
    |signedTerm β i t| ≤ 12*(β i:ℝ)^3*sin t^3*cos t^(count β-1) := by
  by_cases h0 : β i = 0
  · simp [signedTerm,h0]
  have hp : 1 ≤ (β i:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  have hc := cos_pos ht
  have hs := sin_pos ht
  apply le_of_mul_le_mul_right _ hc
  have he : signedTerm β i t*cos t =
      (sin (β i*t)*cos t-β i*(sin t*cos (β i*t)))*side (coeffs β) i t := by
    rw [signedTerm,← side_prod _ i,show coeffs β i = (β i:ℝ) from rfl]
    field_simp
  rw [← abs_of_pos hc,← abs_mul,he,abs_mul,abs_of_pos hc]
  apply le_trans (mul_le_mul (odd_cost hp ht) (side_bound hi ht) (abs_nonneg _) (by positivity))
  rw [mul_assoc _ (cos t^(count β-1)) (cos t),← pow_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.sub_add_cancel hk]

end SmallCaps.Grid

