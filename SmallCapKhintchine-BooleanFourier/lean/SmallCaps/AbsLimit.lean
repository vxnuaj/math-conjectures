import SmallCaps.CLT

noncomputable section
namespace SmallCaps
open Filter MeasureTheory ProbabilityTheory Real Topology Finset

theorem walk_square {n : ℕ} (s : Finset (Fin n)) :
    E (fun x => (∑ i ∈ s, X x i)^2) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert i s hi ih =>
    have e : ∀ x : Cube n,
        (∑ j ∈ insert i s, X x j)^2 + (∑ j ∈ insert i s, X (flip i x) j)^2 =
        2 * (1 + (∑ j ∈ s, X x j)^2) := by
      intro x
      have h : ∑ j ∈ s, X (flip i x) j = ∑ j ∈ s, X x j := by
        apply sum_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [X,flip,hn]
      rw [sum_insert hi,sum_insert hi,h,X_flip]
      have he : X x i ^ 2 = 1 := by simp [X]
      linarith only [he]
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [E_pair i]
    simp only [e,E_mul,E_add,E_const,ih,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem Y_second {n : ℕ} (hn : 0 < n) : E (fun x => Y n x ^ 2) = 1 := by
  have h := walk_square (univ : Finset (Fin n))
  simp only [card_univ,Fintype.card_fin] at h
  simp only [Y,mul_pow,E_mul,walk,h,inv_pow,sq_sqrt (Nat.cast_nonneg n)]
  field_simp

theorem clt_bounded (F : ℝ → ℝ) (hc : Continuous F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    Tendsto (fun n => E (fun x => F (Y n x))) atTop (𝓝 (gaussian F)) := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup F hc C hC
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp clt g
  have hg : gaussian F = ∫ x, g x ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    unfold gaussian
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change F x * φ x = gaussianPDFReal 0 1 x * F x
    simp [φ,gaussianPDFReal,div_eq_mul_inv,mul_comm,mul_left_comm]
  have he : ∀ n, E (fun x => F (Y n x)) = ∫ x, g x ∂(law n : Measure ℝ) := by
    intro n
    change _ = ∫ x, g x ∂(fair n).map (Y n)
    rw [integral_map_of_stronglyMeasurable (measurable_of_finite _) g.continuous.stronglyMeasurable,
      fair_E]
    rfl
  simp_rw [he,hg]
  exact h

theorem clt_abs (b r : ℝ) :
    Tendsto (fun n => E (fun x => |b + r * Y n x|)) atTop
      (𝓝 (gaussian (fun z => |b + r*z|))) := by
  let F := fun z : ℝ => |b+r*z|
  let T := fun (l : ℕ) z => min (F z) (l:ℝ)
  have htc : ∀ l, Continuous (T l) := by intro l; unfold T F; fun_prop
  have ht : ∀ l, Tendsto (fun n => E (fun x => T l (Y n x))) atTop (𝓝 (gaussian (T l))) := by
    intro l
    apply clt_bounded _ (htc _) (C := l)
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg l))]
    exact min_le_right _ _
  have hlim : Tendsto (fun l => gaussian (T l)) atTop (𝓝 (gaussian F)) := by
    have hi : Integrable (fun z => F z * φ z) := by
      have he : (fun z => F z * φ z) = fun z => |b*φ z+r*(z*φ z)| := by
        funext z
        rw [show b*φ z+r*(z*φ z)=(b+r*z)*φ z by ring,abs_mul,abs_of_pos (φ_pos _)]
      rw [he]
      exact ((φ_integrable.const_mul _).add (φ_first.const_mul _)).abs
    apply tendsto_integral_of_dominated_convergence _ _ hi
    · intro l
      exact Eventually.of_forall fun z => by
        have hp : 0 ≤ T l z := le_min (abs_nonneg _) (Nat.cast_nonneg l)
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (φ_pos _).le)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (φ_pos _).le
    · apply Eventually.of_forall
      intro z
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F z))] with l hl
      simp only [T,min_eq_left hl]
    · exact fun l => ((htc l).mul φ_continuous).aestronglyMeasurable
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := (hlim.eventually_const_lt ha).exists
    filter_upwards [(ht l).eventually_const_lt hl] with n hn
    exact hn.trans_le (E_le fun x => min_le_left _ _)
  · intro a ha
    have hlim' := hlim.add (tendsto_natCast_atTop_atTop.const_div_atTop (2*b^2+2*r^2))
    rw [add_zero] at hlim'
    obtain ⟨l,hl,hl'⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_order.mp hlim').2 _ ha)).exists
    have hl0 : 0 < (l:ℝ) := by positivity
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_order.mp ((ht l).add_const ((2*b^2+2*r^2)/l))).2 _ hl'] with n hn h
    apply lt_of_le_of_lt _ h
    have haux : E (fun x => (2*b^2+2*r^2*(Y n x)^2)/(l:ℝ)) = (2*b^2+2*r^2)/l := by
      simp only [div_eq_inv_mul,E_mul,E_add,E_const,Y_second hn,mul_one]
    rw [← haux,← E_add]
    apply E_le
    intro x
    have h2 : (F (Y n x))^2 ≤ 2*b^2+2*r^2*(Y n x)^2 := by
      unfold F
      rw [sq_abs]
      linarith only [sq_nonneg (b-r*Y n x)]
    change F (Y n x) ≤ min (F (Y n x)) (l:ℝ) + _
    rcases le_total (F (Y n x)) (l:ℝ) with hle|hle
    · rw [min_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right hle]
    apply le_add_of_nonneg_of_le hl0.le
    apply (le_div_iff₀ hl0).mpr
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (by simpa only [sq] using h2)

end SmallCaps
