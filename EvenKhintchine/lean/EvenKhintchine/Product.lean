import EvenKhintchine.Shape
import EvenKhintchine.NormalizeOdd

/-! Uniform control of a cosine product on one lobe. -/
noncomputable section
namespace EK.Transition
open Real Finset
variable {n : ℕ} {v t : ℝ}

private theorem sin_error (x : ℝ) : |sin x - x| ≤ 2*x^2 := by
  suffices ∀ y : ℝ, 0 ≤ y → |sin y - y| ≤ 2*y^2 by
    rcases le_total 0 x with h|h
    · exact this x h
    · have he := this (-x) (neg_nonneg.mpr h)
      rw [sin_neg,neg_sub_neg,abs_sub_comm x,neg_sq] at he
      exact he
  intro y hy
  by_cases hu : y ≤ 1
  · exact abs_le.mpr ⟨by nlinarith [sin_ge_sub_cube hy,mul_le_mul_of_nonneg_right hu (sq_nonneg y)],by nlinarith [sin_le hy]⟩
  exact abs_le.mpr ⟨by nlinarith [neg_one_le_sin y], by nlinarith [sin_le_one y]⟩

theorem cos_gaussian_shift (hv : |v| ≤ π/2) (z : ℝ) :
    |cos (v+z)| ≤ exp (-(v^2)/16 + z^2/2) := by
  have hs : |v|/2 ≤ |sin v| := by
    have h := mul_le_sin (abs_nonneg v) hv
    have hp : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    have hh := (mul_le_mul_of_nonneg_right hp (abs_nonneg v)).trans h
    have he : |sin (|v|)| = |sin v| := by
      rcases le_total 0 v with h'|h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h',sin_neg,abs_neg]
    linarith [le_abs_self (sin |v|)]
  have he : |v|/2 ≤ |sin (v+z)| + |z| := by
    have h := abs_sin_sub_sin_le v (v+z)
    rw [show v - (v+z) = -z by ring,abs_neg] at h
    linarith [abs_sub_abs_le_abs_sub (sin v) (sin (v+z))]
  have hq := pow_le_pow_left₀ (show 0 ≤ |v|/2 by positivity) he 2
  rw [div_pow,sq_abs] at hq
  have hu : v^2/8 ≤ sin (v+z)^2 + z^2 := by
    nlinarith [sq_nonneg (|sin (v+z)| - |z|),sq_abs (sin (v+z)),sq_abs z]
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  rw [sq_abs,sq (exp _),← exp_add]
  linarith only [hu, sin_sq_add_cos_sq (v+z),
    add_one_le_exp (-(v^2)/16 + z^2/2 + (-(v^2)/16 + z^2/2))]

private def blend (v z t : ℝ) := cos v * cos z - t * (sin v * sin z)

private theorem blend_bound (hv : |v| ≤ π/2) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    |blend v z t| ≤ exp (-(v^2)/16 + z^2/2) := by
  have he : blend v z t = (1-t)*(cos v*cos z) + t*cos (v+z) := by
    unfold blend
    rw [cos_add]
    ring
  have h0 := cos_gaussian_shift hv 0
  simp only [add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] at h0
  have hh : |cos v*cos z| ≤ exp (-(v^2)/16+z^2/2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (h0.trans (exp_le_exp.mpr (by linarith [sq_nonneg z])))
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul t,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (cos_gaussian_shift hv z) ht.1]

private theorem blend_diff (ht : t ∈ Set.Icc (0:ℝ) 1) (v z : ℝ) :
    |blend v z t - cos v| ≤ |z| := by
  have he : blend v z t - cos v =
      (1-t)*(cos v*(cos z-1)) + t*(cos (v+z)-cos v) := by
    unfold blend
    rw [cos_add]
    ring
  have h0 := abs_cos_sub_cos_le z 0
  simp only [cos_zero,sub_zero] at h0
  have hh : |cos v*(cos z-1)| ≤ |z| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans h0
  have h1 := abs_cos_sub_cos_le (v+z) v
  rw [add_sub_cancel_left] at h1
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul t,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h1 ht.1]

private theorem blend_prod (hv : |v| ≤ π/2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (z : Fin n → ℝ) (s : Finset (Fin n)) (hs : n ≤ #s + 2) :
    |∏ i ∈ s, blend v (z i) t| ≤ exp (-((n:ℝ)-2)*v^2/16 + mass z/2) := by
  rw [abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => blend_bound hv ht (z i))).trans ?_
  rw [← exp_sum, exp_le_exp, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  have hc : (n:ℝ) ≤ #s + (2:ℝ) := by exact_mod_cast hs
  have hq : (∑ i ∈ s, z i^2) ≤ mass z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith only [hq,mul_le_mul_of_nonneg_right hc (sq_nonneg v)]

private theorem blend_erase (hv : |v| ≤ π/2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (z : Fin n → ℝ) (i j : Fin n) (h : |z j| ≤ |z i|) :
    |(∏ k ∈ univ.erase i, blend v (z k) t) - (∏ k ∈ univ.erase j, blend v (z k) t)| ≤
      2 * |z i| * exp (-((n:ℝ)-2)*v^2/16 + mass z/2) := by
  by_cases he : i = j
  · rw [he, sub_self,abs_zero]; positivity
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨he,mem_univ _⟩
  rw [← mul_prod_erase _ _ hj, ← mul_prod_erase (univ.erase j) _ hi,
    erase_right_comm,← sub_mul,abs_mul]
  apply mul_le_mul _ (blend_prod hv ht z _ (by
    simp only [card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega)) (abs_nonneg _) (by positivity)
  linarith only [h,blend_diff ht v (z j),blend_diff ht v (z i),
    abs_sub_le (blend v (z j) t) (cos v) (blend v (z i) t),
    abs_sub_comm (cos v) (blend v (z i) t)]

private theorem blend_deriv (hv : |v| ≤ π/2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (z : Fin n → ℝ) :
    |∑ i, (∏ k ∈ univ.erase i, blend v (z k) t) * sin (z i)| ≤
      (|∑ i, z i| + 4 * mass z) * exp (-((n:ℝ)-2)*v^2/16 + mass z/2) := by
  let Q (i : Fin n) := ∏ k ∈ univ.erase i, blend v (z k) t
  let E := exp (-((n:ℝ)-2)*v^2/16 + mass z/2)
  have hE : 0 ≤ E := (exp_pos _).le
  have hQ (i : Fin n) : |Q i| ≤ E := blend_prod hv ht z _ (by
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨j,-,hj⟩ := exists_min_image _ (fun i => |z i|) hn'
  have he (i : Fin n) : |Q i * sin (z i) - Q j * z i| ≤ 4 * z i ^ 2 * E := by
    rw [show Q i * sin (z i) - Q j * z i = Q i * (sin (z i) - z i) +
      (Q i-Q j)*z i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hi : |Q i-Q j| ≤ 2 * |z i| * E := blend_erase hv ht z i j (hj i (mem_univ _))
    have h1 := mul_le_mul (hQ i) (sin_error (z i)) (abs_nonneg _) hE
    have h2 := mul_le_mul_of_nonneg_right hi (abs_nonneg (z i))
    rw [mul_right_comm _ E, mul_assoc 2, ← sq, sq_abs] at h2
    linarith only [h1,h2]
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => he i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at hh
  have hj' := mul_le_mul_of_nonneg_right (hQ j) (abs_nonneg (∑ i,z i))
  rw [← abs_mul] at hj'
  change |∑ i, Q i * sin (z i)| ≤ (|∑ i, z i| + 4 * mass z)*E
  unfold mass
  linarith only [hh,hj',abs_sub_abs_le_abs_sub (∑ i,Q i * sin (z i)) (Q j * ∑ i,z i)]


/-- Decoupling a common angle. Only the signed sum of the displacements enters
linearly. The bound remains valid at zeros of individual cosines. -/
theorem product_decouple (hn : 0 < n) (hv : |v| ≤ π/2) (z : Fin n → ℝ) :
    |(∏ i, cos (v + z i)) - cos v ^ n * ∏ i, cos (z i)| ≤
      |v| * ((|∑ i, z i| + 4 * mass z) * exp (-((n:ℝ)-2)*v^2/16 + mass z/2)) := by
  let F := fun t : ℝ => ∏ i, blend v (z i) t
  let G := fun t : ℝ => -sin v * ∑ i, (∏ k ∈ univ.erase i, blend v (z k) t) * sin (z i)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have h (i : Fin n) (_ : i ∈ univ) :
        HasDerivAt (blend v (z i)) (-(sin v * sin (z i))) t := by
      unfold blend
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (sin v * sin (z i))).const_sub
        (cos v * cos (z i))
    convert! HasDerivAt.finsetProd h using 1
    · ext; simp [F]
    · unfold G; rw [mul_sum]
      exact sum_congr rfl fun _ _ => by rw [smul_eq_mul];ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G (zero_lt_one' ℝ)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have h1 : F 1 = ∏ i, cos (v+z i) := by simp [F,blend,cos_add]
  have h0 : F 0 = cos v ^ n * ∏ i, cos (z i) := by simp [F,blend,prod_mul_distrib]
  rw [sub_zero,div_one,h1,h0] at he
  rw [← he]
  unfold G
  rw [abs_mul,abs_neg]
  exact mul_le_mul abs_sin_le_abs (blend_deriv hv ⟨ht.1.le,ht.2.le⟩ hn z)
    (abs_nonneg _) (abs_nonneg _)
end EK.Transition
