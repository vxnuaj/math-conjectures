import SmallCaps.InversePoint

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem normalize_dev (e : Vec n) :
    ∃ w : Vec n, normSq w ≤ 1 ∧ ∀ x, lin e x = √(normSq e)*lin w x := by
  rcases (nn e).eq_or_lt with h|h
  · have he (i : Fin n) : e i = 0 := by
      have h1 : (e i)^2 ≤ normSq e :=
        single_le_sum (f := fun j => (e j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith
    exact ⟨e,by linarith only [h],by simp [lin,he]⟩
  refine ⟨fun i => (1/√(normSq e))*e i,?_,?_⟩
  · rw [scaled_norm,div_pow,sq_sqrt h.le]
    field_simp
    exact le_rfl
  intro x
  rw [lin_scaled,← mul_assoc,mul_one_div_cancel (sqrt_pos_of_pos h).ne',one_mul]

theorem power_nn (o : Bool) (hs : 0 ≤ s) : 0 ≤ power o s := by
  unfold power
  split <;> positivity

theorem Row.bump_bound (H : Row d B) (hc : 0 < c) (hu : c ≤ 1) :
    E (fun x => bump (c*lin d x)) ≤ 2880*(B/c) := by
  simpa [lin] using H.local_moment (w := 0) (by simp [normSq]) hc hu

theorem Row.global (H : Row d B) (o : Bool) : defect o d ≤ 28800*B := by
  have h := H.bump_bound zero_lt_one le_rfl
  simp only [one_mul,div_one] at h
  apply le_trans _ (show 10*E (fun x => bump (lin d x)) ≤ 28800*B by linarith only [h])
  rw [← E_mul]
  exact E_le fun x => gap_bound o _

theorem Row.backward (H : Row d B) (hp : phaseParity o p) (ha : |a-1| ≤ c)
    (hc : 0 < c) (hu : c ≤ 1/2) (hs : √(normSq (dev d p a)) ≤ 1) :
    defect o d ≤ 300000*B*(c+power o √(normSq (dev d p a))) := by
  let s := √(normSq (dev d p a))
  obtain ⟨w,hw,h⟩ := normalize_dev (dev d p a)
  have he (x : Cube n) : gap o (lin d x) ≤
      90*c^2*bump (c*lin d x)+80*power o s*((1+lin w x^2)*bump (lin d x)) := by
    obtain ⟨l,hl,h'⟩ := dev_lin hp d a x
    exact total_point h' ha hu (sqrt_nonneg _) hs (hl.symm.trans (h x))
  apply (E_le he).trans
  rw [E_add,E_mul,E_mul (80*power o s)]
  have h1 := H.bump_bound hc (by linarith only [hu])
  have h2 := H.local_moment hw zero_lt_one le_rfl
  simp only [one_mul,div_one] at h2
  have hv : 0 ≤ power o s := power_nn o (sqrt_nonneg _)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [← mul_assoc (90*c^2) 2880,
    show 90*c^2*2880*(B/c) = 259200*B*c by field_simp; ring]
  change _ ≤ 300000*B*(c+power o s)
  linarith only [mul_pos H.pos hc,mul_nonneg H.pos.le hv]


theorem Fit.power_cost (H : Fit A o B d) (hr : 0 < r) (p : Fin n → ℤ) :
    phaseCost o A r p = |fourth A/r^2-1|+power o √(normSq (dev d p (B/r))) := by
  rw [phaseCost,H.err hr,power,sq_sqrt (nn _)]

theorem Fit.sufficient (H : Fit A o B d) (hr : 0 < r) (hp : phaseParity o p) :
    loss o d B ≤ 3000000*(phaseCost o A r p + B) := by
  have hb := H.row.pos
  have hv : 0 ≤ phaseCost o A r p := (abs_nonneg _).trans (phase_nonneg _ _ _ _)
  unfold loss
  rcases le_total (1/8) (phaseCost o A r p) with h|h
  · have he : defect o d/B ≤ 28800 := (div_le_iff₀ hb).mpr (H.row.global o)
    linarith only [h,he,hb]
  let c := |B/r-1|+B
  have hc : 0 < c := by unfold c; positivity
  have h1 : c ≤ |fourth A/r^2-1|+5*B := by
    unfold c
    linarith only [H.ratio_cost hr,mul_le_of_le_one_left hb.le H.row.one]
  have h2 : c ≤ 1/2 := by
    linarith only [h1,h,H.row.small,phase_nonneg A r p o]
  have h3 : √(normSq (dev d p (B/r))) ≤ 1 := by
    rw [H.power_cost hr] at h
    have h4 := abs_nonneg (fourth A/r^2-1)
    unfold power at h
    split at h
    · apply le_of_sq_le_sq _ zero_le_one
      linarith only [h,h4]
    linarith only [h,h4]
  have h4 := H.row.backward hp (show |B/r-1| ≤ c by unfold c; linarith) hc h2 h3
  have h5 : defect o d/B ≤ 300000*(c+power o √(normSq (dev d p (B/r)))) :=
    (div_le_iff₀ hb).mpr (by linarith only [h4])
  linarith only [h5,h1,H.power_cost hr p,hv,hb]

theorem backward {C : ℝ} (hc : 500000000000000 ≤ C) (hn : normSq A = 1)
    (hu : fourth A ≤ 1/10000) (hr : 0 < r) (hp : phaseParity o p) :
    endpointGap o A ≤ C*(phaseCost o A r p+√(fourth A)) := by
  obtain ⟨B,d,H⟩ := choose_scale o hn hu
  have hv : 0 ≤ phaseCost o A r p := (abs_nonneg _).trans (phase_nonneg _ _ _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith only [H.loss_bounds.2,H.sufficient hr hp,H.B_le,hv,H.row.pos]

end SmallCaps.QI

