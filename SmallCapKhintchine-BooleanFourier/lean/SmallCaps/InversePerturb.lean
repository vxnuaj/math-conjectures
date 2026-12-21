import SmallCaps.InverseEndpoints

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

/-! Append one free sign to a flat walk. -/
def pair (t x : ℝ) := (|x+t|+|x-t|)/2
def mAbs (k : ℕ) := E (fun x : Cube k => |walk x|)
def rate (o : Bool) (t : ℝ) := if o then 0 else t
def rad (k : ℕ) (t : ℝ) := 1/√((k:ℝ)+t^2)
def pert (k : ℕ) (t : ℝ) := hybrid k 1 (rad k t) (rad k t*t)
def base (k : ℕ) : Fin (k+1) → ℤ := Fin.append (fun _ => 1) (fun _ => 0)

theorem rad_pos (hk : 0 < k) (t : ℝ) : 0 < rad k t := by unfold rad; positivity

theorem pert_norm (hk : 0 < k) (t : ℝ) : normSq (pert k t) = 1 := by
  rw [pert,normSq,Fin.sum_univ_add]
  simp only [hybrid,Fin.append_left,Fin.append_right,sum_const,card_univ,
    Fintype.card_fin,Nat.cast_one,nsmul_eq_mul,one_mul,sqrt_one,div_one,rad,mul_pow,div_pow,
    sq_sqrt (by positivity : 0 ≤ (k:ℝ)+t^2)]
  field_simp

theorem pert_fourth (k : ℕ) (t : ℝ) : fourth (pert k t) = ((k:ℝ)+t^4)*rad k t^4 := by
  rw [pert,fourth,Fin.sum_univ_add]
  simp only [hybrid,Fin.append_left,Fin.append_right,sum_const,card_univ,
    Fintype.card_fin,Nat.cast_one,nsmul_eq_mul,one_mul,sqrt_one,div_one]
  ring

theorem base_sum (k : ℕ) : (∑ i, base k i) = (k:ℤ) := by
  rw [Fin.sum_univ_add]
  simp [base]

theorem base_parity (hp : parity o k) : phaseParity o (base k) := by
  rw [phaseParity,base_sum]
  cases o <;> simpa [parity] using hp

theorem pert_error (hk : 0 < k) (ht : 0 ≤ t) :
    phaseErrorSq (pert k t) (rad k t) (base k) = t^2 := by
  have hp := rad_pos hk t
  rw [phaseErrorSq,Fin.sum_univ_add]
  simp [base,pert,hybrid,abs_of_pos hp,abs_of_nonneg (mul_nonneg hp.le ht)]
  field_simp

theorem pert_scale (hk : 0 < k) (t : ℝ) :
    fourth (pert k t)/(rad k t)^2 = ((k:ℝ)+t^4)/((k:ℝ)+t^2) := by
  have hp := rad_pos hk t
  rw [pert_fourth,show rad k t^4 = rad k t^2 * rad k t^2 by ring,
    ← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  unfold rad
  rw [div_pow,sq_sqrt (by positivity)]
  ring

theorem mean_pair (k : ℕ) : E (fun x : Cube k => pair 1 (walk x)) = mAbs (k+1) := by
  rw [mAbs,walk_law _ (fun x => |x|),bin_step,pow_succ,div_mul_eq_div_div,
    ← walk_law,E,E]
  simp only [pair,← sum_div]
  ring

theorem pair_linear (ht : 0 ≤ t) (hu : t ≤ 1) (x : Cube k) :
    pair t (walk x) = (1-t)*|walk x|+t*pair 1 (walk x) := by
  rw [walk_eq]
  obtain ⟨j,h⟩ := block_parity univ (fun _ => 1) x
  rw [h,card_univ,Fintype.card_fin]
  unfold pair
  rcases lt_trichotomy (2*j) k with hl|hl|hl
  · have he : 2*(j:ℝ)+1 ≤ k := by exact_mod_cast hl
    repeat rw [abs_of_nonpos (by linarith)]
    ring
  · have he : 2*(j:ℝ) = k := by exact_mod_cast hl
    rw [he,sub_self]
    simp [abs_of_nonneg ht]
  have he : (k:ℝ)+1 ≤ 2*j := by exact_mod_cast hl
  repeat rw [abs_of_nonneg (by linarith)]
  ring


theorem walk_shift (hk : 0 < k) (hp : parity o k) (t : ℝ) :
    (1-t)*mAbs k + t*mAbs (k+1) = (1+rate o t/k)*mAbs k := by
  unfold mAbs
  cases o
  · have ho : Even k := hp
    have hh : Odd (k+1) := by obtain ⟨i,rfl⟩ := ho; exact ⟨i,by omega⟩
    rw [even_mean ho,walk_mean hh,rate,if_neg (by decide)]
    push_cast
    field_simp
    ring
  have ho : Odd k := hp
  have hh : Even (k+1) := by obtain ⟨i,rfl⟩ := ho; exact ⟨i+1,by omega⟩
  rw [walk_mean ho,even_mean hh,rate,if_pos rfl]
  push_cast
  rw [zero_div,show k+1+1=k+2 by omega]
  linarith only [congrArg (t*·) (u_step ho)]

theorem pair_step (x t : ℝ) : E (fun y : Cube 1 => |x+t*Y 1 y|) = pair t x := by
  have h (y : Cube 1) :
      |x+t*Y 1 y| + |x+t*Y 1 (flip 0 y)| = 2*pair t x := by
    simp only [Y,Nat.cast_one,sqrt_one,inv_one,one_mul,walk,Fin.sum_univ_one,X_flip]
    unfold X pair
    split <;> simp [sub_eq_add_neg,add_comm] <;> ring
  have he := E_pair 0 (fun y : Cube 1 => |x+t*Y 1 y|)
  simp_rw [h] at he
  rw [E_const] at he
  linarith only [he]

theorem pert_moment (hk : 0 < k) (hp : parity o k) (ht : 0 ≤ t) (hu : t ≤ 1) :
    moment (pert k t) = rad k t*((1+rate o t/k)*mAbs k) := by
  have he (x : Cube k) (y : Cube 1) :
      |lin (pert k t) (Fin.append x y)| = rad k t*|walk x+t*Y 1 y| := by
    rw [pert,hybrid_lin,mul_assoc,← mul_add,abs_mul,abs_of_pos (rad_pos hk t)]
  rw [moment,split_cube]
  simp_rw [he,E_mul (rad k t),pair_step,pair_linear ht hu]
  rw [E_add,E_mul,E_mul,mean_pair]
  exact congrArg (rad k t*·) (walk_shift hk hp t)

end SmallCaps.QI

