import SmallCaps.SineKernel

noncomputable section
namespace SmallCaps
open Real Filter Topology MeasureTheory Finset
variable {n k : ℕ} {a : Vec n} {t : ℝ}

/-! Fourier comparison on the first half-period. -/

def cubeCos (a : Vec n) (t : ℝ) := E fun x => cos (lin a x * t)

theorem cubeCos_even (a : Vec n) (t : ℝ) : cubeCos a (-t) = cubeCos a t := by
  simp [cubeCos]

theorem cubeCos_zero (a : Vec n) : cubeCos a 0 = 1 := by
  simp [cubeCos, E_const]

theorem cos_partial_prod (a : Vec n) (s : Finset (Fin n)) (t : ℝ) :
    E (fun x => cos ((∑ i ∈ s, a i * X x i) * t)) = ∏ i ∈ s, cos (a i * t) := by
  induction s using Finset.induction_on with
  | empty => simp [E_const]
  | @insert i s hi ih =>
    let P := fun x : Cube n => cos ((∑ j ∈ insert i s, a j * X x j) * t)
    have h : ∀ x, P x + P (flip i x) =
        2 * cos (a i * t) * cos ((∑ j ∈ s, a j * X x j) * t) := by
      intro x
      have e : (∑ j ∈ s, a j * X (flip i x) j) = ∑ j ∈ s, a j * X x j := by
        apply sum_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [X,flip,hn]
      unfold P
      rw [sum_insert hi,sum_insert hi,e,X_flip,add_mul,add_mul,cos_add,cos_add,
        mul_neg,neg_mul,cos_neg,sin_neg]
      cases hx : x i <;> simp [X,hx] <;> ring
    have hh := E_pair i P
    simp_rw [h] at hh
    rw [E_mul,ih] at hh
    rw [prod_insert hi]
    change E P = _
    linear_combination hh / 2

theorem cubeCos_prod (a : Vec n) (t : ℝ) :
    cubeCos a t = ∏ i, cos (|a i| * t) := by
  unfold cubeCos lin
  rw [cos_partial_prod]
  apply prod_congr rfl
  intro i _
  rcases le_total 0 (a i) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,cos_neg]

theorem cubeCos_ones (k : ℕ) (t : ℝ) :
    cubeCos (fun _ : Fin k => 1) t = cos t ^ k := by
  simp [cubeCos_prod]

theorem tan_contract {d t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    sin (d*t) * cos t ≤ d * sin t * cos (d*t) := by
  let F (z : ℝ) := d*sin z*cos (d*z) - sin (d*z)*cos z
  have hder (z : ℝ) : HasDerivAt F ((1-d^2)*sin z*sin (d*z)) z := by
    have h := (hasDerivAt_id' z).const_mul d
    convert (((hasDerivAt_sin z).const_mul d).fun_mul h.cos).fun_sub
      (h.sin.fun_mul (hasDerivAt_cos z)) using 1 <;> try rfl
    ring
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun z => (hder z).continuousAt).continuousOn
    · exact fun z _ => (hder z).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(hder z).deriv]
    obtain ⟨hz₀,hz₁⟩ := Set.mem_Icc.mp (interior_subset hz)
    have hzπ : z ≤ π := by linarith [pi_pos]
    have hdz : d*z ≤ z := mul_le_of_le_one_left hz₀ hd1
    exact mul_nonneg (mul_nonneg (by nlinarith) (sin_nonneg_of_nonneg_of_le_pi hz₀ hzπ))
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (hdz.trans hzπ))
  have h := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa [F] using h

theorem log_cos_contract {d t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t < π/2) :
    d^2*log (cos t) ≤ log (cos (d*t)) := by
  let F (z : ℝ) := log (cos (d*z)) - d^2*log (cos z)
  have cp (z : ℝ) (hz : z ∈ Set.Icc 0 t) : 0 < cos z ∧ 0 < cos (d*z) := by
    have hz₀ := hz.1
    have hz₁ := hz.2.trans_lt ht'
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hz₁⟩,cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos],(mul_le_of_le_one_left hz₀ hd1).trans_lt hz₁⟩⟩
  have hder (z : ℝ) (hz : z ∈ Set.Icc 0 t) :
      HasDerivAt F (-sin (d*z)*d / cos (d*z) - d^2*(-sin z / cos z)) z := by
    obtain ⟨c,c'⟩ := cp z hz
    have h := (hasDerivAt_id' z).const_mul d
    simpa [F] using (h.cos.log c'.ne').fun_sub (((hasDerivAt_cos z).log c.ne').const_mul (d^2))
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hder z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hder z (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hm := interior_subset hz
    rw [(hder z hm).deriv]
    obtain ⟨c,c'⟩ := cp z hm
    have h := mul_le_mul_of_nonneg_left (tan_contract hd hd1 hm.1 (hm.2.trans ht'.le)) hd
    field_simp
    linarith only [h]
  have h := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa [F] using h


theorem cubeCos_low (ha : cap a 1) (hk : normSq a ≤ k)
    (ht : 0 ≤ t) (ht' : t < π/2) :
    cos t ^ k + ((k:ℝ) - normSq a) / 2 * (cos t ^ k - cos t ^ (k+2)) ≤ cubeCos a t := by
  have ct := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [pi_pos],ht'⟩
  have cp (i : Fin n) : 0 < cos (|a i| * t) :=
    lt_of_lt_of_le ct (cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [pi_pos]) (mul_le_of_le_one_left ht (ha i)))
  have hlog : normSq a * log (cos t) ≤ log (cubeCos a t) := by
    rw [cubeCos_prod,log_prod (fun i _ => (cp i).ne'),normSq,sum_mul]
    apply sum_le_sum
    intro i _
    simpa [sq_abs] using log_cos_contract (abs_nonneg _) (ha i) ht ht'
  have hc : 0 < cubeCos a t := by
    rw [cubeCos_prod]
    exact prod_pos fun i _ => cp i
  let v := (normSq a - (k:ℝ))*log (cos t)
  have h₁ : (k - normSq a) / 2 * (1 - cos t^2) ≤ v := by
    have hl : (1 - cos t^2)/2 ≤ -log (cos t) := by
      nlinarith [log_le_sub_one_of_pos ct,sq_nonneg (1 - cos t)]
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk)]
  calc
    _ = cos t^k * ((k - normSq a) / 2 * (1 - cos t^2) + 1) := by rw [pow_add]; ring
    _ ≤ cos t^k * exp v := mul_le_mul_of_nonneg_left
      ((add_le_add_left h₁ 1).trans (add_one_le_exp v)) (by positivity)
    _ = exp (normSq a * log (cos t)) := by
      conv_rhs => rw [show normSq a * log (cos t) = k * log (cos t) + v by unfold v; ring,
        exp_add,exp_nat_mul,exp_log ct]
    _ ≤ exp (log (cubeCos a t)) := exp_le_exp.mpr hlog
    _ = _ := exp_log hc

theorem cubeCos_pair (ha : cap a 1) (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    0 ≤ cubeCos a t + cubeCos a (π - t) := by
  have h : |cubeCos a (π-t)| ≤ cubeCos a t := by
    rw [cubeCos_prod,cubeCos_prod,abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    have hm := mul_le_of_le_one_left pi_pos.le (ha i)
    have hn := abs_nonneg (a i)
    rw [abs_le]
    constructor
    · rw [← cos_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn (by linarith))
        (by nlinarith) (by linarith)
    · exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith) (by nlinarith)
  linarith [neg_le_abs (cubeCos a (π-t))]

end SmallCaps

