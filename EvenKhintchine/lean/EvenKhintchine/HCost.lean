import EvenKhintchine.Optimal
import EvenKhintchine.BranchCost

noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition
variable {n m : ℕ} {a b : Fin n → ℝ}

theorem lengths_cost (ha : energy a = 1) (hb : energy b = 1) :
    ∑ i, (|a i| - |b i|)^2 ≤ 2 * angleLoss a b := by
  have h : |pairing a b| ≤ ∑ i, |a i| *|b i| := by
    simpa only [pairing,abs_mul] using abs_sum_le_sum_abs (fun i => a i*b i) univ
  have h1 := angle_nn ha hb
  unfold angleLoss at *
  have h2 : |pairing a b| ≤ 1 := by rw [abs_le];constructor <;> nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (pairing a b))
  rw [← sq,sq_abs,mul_one] at h3
  simp only [sub_sq,sq_abs,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  unfold energy at ha hb
  linarith only [h,h3,ha,hb]

def reference (t : Fin (m+1) → ℝ) :=
  t = flat (m+1) ∨ ∃ j, t = pad j

theorem choose_cost (a : Fin (m+1) → ℝ) :
    ∃ t, Transition.cost a t = Transition.dist a ∧ reference t := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => Transition.cost a (pad j))
  rw [Transition.dist,hj]
  rcases le_total (Transition.cost a (flat (m+1))) (Transition.cost a (pad j)) with hl|hl
  · exact ⟨_,(min_eq_left hl).symm,Or.inl rfl⟩
  · exact ⟨_,(min_eq_right hl).symm,Or.inr ⟨j,rfl⟩⟩

private theorem pad_flat_diff (hm : 0 < m) (j : Fin (m+1)) :
    (m:ℝ)*(∑ i, (pad j i^2 - flat (m+1) i^2)^2) ≤ ∑ i, (pad j i-flat (m+1) i)^2 := by
  apply le_trans _ (single_le_sum (f:=fun i => (pad j i-flat (m+1) i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))
  simp only [flat,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _),
    show pad j j = 0 by simp [pad],zero_sub,neg_sq]
  have h := pad_C hm j
  rw [offset_quartic,defect] at h
  rw [eq_div_iff (by positivity : (m:ℝ) ≠ 0)] at h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(m+1:ℕ):ℝ))
  linarith only [h]

theorem reference_diff (hm : 0 < m) {t u : Fin (m+1) → ℝ}
    (ht : reference t) (hu : reference u) :
    (m:ℝ)*(∑ i, (t i^2-u i^2)^2) ≤ ∑ i, (t i-u i)^2 := by
  rcases ht with rfl|⟨j,rfl⟩ <;> rcases hu with rfl|⟨k,rfl⟩
  · simp
  · simpa only [sub_sq_comm (pad k _ ^2),sub_sq_comm (pad k _)] using pad_flat_diff hm k
  · exact pad_flat_diff hm j
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h : (m:ℝ) * ((1 / √(m:ℝ))^2)^2 = (1 / √(m:ℝ))^2 := by
    rw [div_pow,one_pow,sq_sqrt (by positivity)]
    field_simp
  unfold pad
  split_ifs <;> simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,neg_sq,sub_zero,h,le_refl,sub_self,mul_zero]

theorem via_refs (a b t u : Fin n → ℝ) :
    ∑ i, (a i-b i)^2 ≤ 6/5*(∑ i, (t i-u i)^2) +
      12*((∑ i, (a i-t i)^2)+(∑ i, (b i-u i)^2)) := by
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [sq_nonneg (t i-u i-5*((a i-t i)-(b i-u i))),
    sq_nonneg ((a i-t i)+(b i-u i))]

theorem coordinate_dispersion {a b : Fin (m+1) → ℝ}
    (hm : 2 ≤ m) (ha : energy a = 1) (hb : energy b = 1) :
    ∑ i, (a i^2-b i^2)^2 ≤ 3/2*angleLoss a b +
      24*(Transition.dist a + Transition.dist b) := by
  obtain ⟨t,ht,ht'⟩ := choose_cost a
  obtain ⟨u,hu,hu'⟩ := choose_cost b
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by linarith
  have h0 := via_refs (fun i => a i^2) (fun i => b i^2) (fun i => t i^2) (fun i => u i^2)
  have h1 := via_refs t u (fun i => |a i|) (fun i => |b i|)
  simp only [sub_sq_comm (t _) |(_ : ℝ)|, sub_sq_comm (u _) |(_ : ℝ)|] at h1
  have hr := reference_diff (by omega) ht' hu'
  have hs : (∑ i,(t i^2-u i^2)^2) ≤
      6/5*angleLoss a b + 18*((∑ i,(|a i|-t i)^2)/(↑(m+1:ℕ):ℝ)+
        (∑ i,(|b i|-u i)^2)/(↑(m+1:ℕ):ℝ)) := by
    have aux (y : ℝ) (hy : 0 ≤ y) : 12*y ≤ m*(18*(y/(↑(m+1:ℕ):ℝ))) := by
      rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hm' hy]
    apply le_of_mul_le_mul_left _ hn
    linarith only [hr,h1,lengths_cost ha hb,
      mul_le_mul_of_nonneg_right hm' (angle_nn ha hb),
      aux (∑ i,(|a i|-t i)^2) (by positivity),aux (∑ i,(|b i|-u i)^2) (by positivity)]
  rw [← ht,← hu,Transition.cost,Transition.cost]
  linarith only [h0,hs,angle_nn ha hb,
    show 0 ≤ ∑ i,(a i^2-t i^2)^2 by positivity,show 0 ≤ ∑ i,(b i^2-u i^2)^2 by positivity,
    show 0 ≤ (∑ i,(|a i|-t i)^2)/(↑(m+1:ℕ):ℝ) by positivity,
    show 0 ≤ (∑ i,(|b i|-u i)^2)/(↑(m+1:ℕ):ℝ) by positivity]

theorem cost_angle (ha : energy a = 1) (hb : energy b = 1) (t : Fin n → ℝ) :
    Transition.cost b t ≤ 2*Transition.cost a t + 20*angleLoss a b := by
  let u i := |a i|
  have h0 : Transition.cost u t = Transition.cost a t := by simp [u,Transition.cost]
  have hh := cost_via b t u (fun i => abs_nonneg _)
  rw [h0] at hh
  have hlen := lengths_cost ha hb
  have h1 (i : Fin n) : (b i^2-u i^2)^2 ≤ 4*(|a i|-|b i|)^2 := by
    have hs (a : Fin n → ℝ) (ha : energy a = 1) : a i^2 ≤ 1 :=
      (single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq ha
    have h2 : (|a i|+|b i|)^2 ≤ 4 := by
      nlinarith only [hs a ha,hs b hb,sq_abs (a i),sq_abs (b i),sq_nonneg (|a i|-|b i|)]
    unfold u
    rw [← sq_abs (b i),sq_sub_sq, mul_pow]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (|a i|-|b i|))
    linarith only [h3]
  have h2 := sum_le_sum (s:=univ) fun i _ => h1 i
  rw [← mul_sum] at h2
  have h3 : 1 ≤ (n:ℝ) := by
    have hn : 0 < n := by by_contra! hn; obtain rfl := Nat.eq_zero_of_le_zero hn; simp [energy] at ha
    exact_mod_cast hn
  have h4 : (∑ i, (|b i|-u i)^2) / n ≤ ∑ i, (|a i|-|b i|)^2 := by
    apply (div_le_self (by positivity) h3).trans
    exact le_of_eq (sum_congr rfl fun i _ => by unfold u;ring)
  apply hh.trans
  unfold Transition.cost at *
  linarith only [h2,h4,hlen]
end EK.Hilbert
