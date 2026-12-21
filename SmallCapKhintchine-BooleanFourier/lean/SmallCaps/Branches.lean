import SmallCaps.Reduction
import SmallCaps.Comparison

noncomputable section
open Finset Real
namespace SmallCaps
variable {n m : ℕ} {a : Vec n} {f : Cube n → ℝ} {b θ t : ℝ}

def Kinterval (m : ℕ) (b : ℝ) :=
  1 / √((m+2:ℕ):ℝ) ≤ b ∧ b < 1 / √(m:ℝ)
def Finterval (m : ℕ) (θ : ℝ) := u (m+2) ≤ θ ∧ θ < u m

/-- The shared far-tail threshold, together with residual scalar bounds. -/
structure Window (m : ℕ) (Λ : ℝ) : Prop where
  one : 1 ≤ Λ
  size : 32*(max Λ large)^2 ≤ m
  distance : 4 < (m:ℝ) * (1-response Λ)
  small : ∀ z, cutoff m * M (m+2) ≤ corr m z → 2*z*R m z ≤ u (m+2)

theorem eventual_window {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → Window m Λ := by
  obtain ⟨m₁,hs⟩ := eventual_small
  obtain ⟨m₂,he⟩ := exists_nat_gt (32*(max Λ large)^2)
  obtain ⟨m₃,hf⟩ := exists_nat_gt (4 / (1-response Λ))
  refine ⟨max m₁ (max m₂ m₃),fun m hm ho => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  exact ⟨hΛ, he.le.trans (Nat.cast_le.mpr h3),
    (div_lt_iff₀ (sub_pos.mpr (response_lt Λ))).mp (hf.trans_le (Nat.cast_le.mpr h4)), hs _ h1 ho⟩

variable {Λ : ℝ}

/-- The omitted variance is controlled by the total active shortfall. -/
theorem variance_budget (s : Finset (Fin n)) (hc : unitCap a b) (hs : s.card = m) :
    tail a s ^ 2 ≤ 1 - m*b^2 + 2*b*(m*b - mass s a) := by
  unfold tail mass
  rw [Real.sq_sqrt (by positivity)]
  have h := s.sum_add_sum_compl (fun i => a i ^ 2)
  have h' := hc.1
  unfold normSq at h'
  have aux := sum_nonneg (s := s) (fun i _ => sq_nonneg (b - |a i|))
  simp only [sub_sq, sq_abs, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, hs, ← mul_sum] at aux
  linarith only [h,h',aux]

theorem cutoff_pos (ho : Odd m) : 0 < cutoff m := by
  have hp := M_pos ho.pos
  have hp' := M_pos (show 0 < m+2 by omega)
  have hge : (1:ℝ) ≤ m := by exact_mod_cast ho.pos
  have h : (2:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith
  have hs := V_step ho
  have hm : 0 < V m := sq_pos_of_pos hp
  have he : V m < 4 * V (m+2) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ((m:ℝ)+1))
    rw [mul_assoc,hs]
    linarith only [mul_le_mul_of_nonneg_left h hm.le,hm]
  have e : M m < 2 * M (m+2) := by
    apply (sq_lt_sq₀ hp.le (by positivity : 0 ≤ 2 * M (m+2))).mp
    unfold V at he
    linarith
  exact div_pos (sub_pos.mpr e) (u_pos ho.pos)

theorem common_cap (ho : Odd m) (hb : Kinterval m b) :
    b ≤ u m / M (m+2) := by
  have hp := M_pos (show 0 < m+2 by omega)
  have hpos := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ho.pos)
  apply hb.2.le.trans
  rw [div_le_div_iff₀ hpos hp, one_mul, mul_comm (u m)]
  exact (M_step ho).le

theorem K_dichotomy (ho : Odd m) (hb : Kinterval m b) (hl : Locate m) (hd : Decrease m)
    (hg : Window m Λ) (stop : Stop Λ)
    (hc : unitCap a b) (hp : M (m+2) ≤ moment a) :
    (flat (m+2) a ∧ moment a = M (m+2)) ∨ moment a < G m b := by
  have e : E (fun x => sg (lin a x) * lin a x) = moment a := by simp only [sg_mul, moment]
  have hcap : cap a (u m / M (m+2)) := fun i => (hc.2 i).trans (common_cap ho hb)
  rcases separate hl hd hc.1 hcap (f := fun x => sg (lin a x))
      (fun _ => sg_bound _) (hp.trans e.ge) with ⟨ha,_,hv⟩|⟨s,hs,hlo⟩
  · exact Or.inl ⟨ha,e.symm.trans hv⟩
  right
  have hu := active_cap s hc.2
  rw [hs] at hu
  have hy := variance_budget s hc hs
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  have hb1 : (m:ℝ)*b^2 < 1 := by
    have hh := (lt_div_iff₀ (sqrt_pos_of_pos hm)).mp hb.2
    have hs' := (sq_lt_sq₀ (by positivity : 0 ≤ b * √(m:ℝ)) zero_le_one).mpr hh
    rw [mul_pow,sq_sqrt hm.le,one_pow,mul_comm] at hs'
    exact hs'
  have hr₀ := sqrt_pos_of_pos (sub_pos.mpr hb1)
  have hr : 0 < tail a s := by
    apply sqrt_pos_of_pos
    have hv := active_bound s hc.2
    have hm' := s.sum_add_sum_compl (fun i => a i ^ 2)
    have hh := hc.1
    unfold normSq at hh
    linarith only [hv,hm',hh,hb1,mul_le_mul_of_nonneg_left hu hbp.le]
  have hp' := (cutoff_pos ho).trans_le hlo
  have hlower : (m:ℝ)*(m - mass s a ^ 2) ≤ 2 := by
    apply le_trans _ (cutoff_sq ho)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      ((sq_le_sq₀ (cutoff_pos ho).le hp'.le).mpr hlo) _) hm.le
  obtain ⟨hl,hz⟩ := far_tail (hg.one.trans (le_max_left _ _)) hg.size
    hbp hp' hr hb1.le hu hlower hy
  have hz' := (le_max_left _ _).trans hz
  have hz'' := (max_le (hg.one.trans hz') ((le_max_right Λ large).trans hz) : max 1 large ≤ _)
  have hshift := shift ho hr hr₀ (sub_nonneg.mpr hu) hl
    (by rw [sq_sqrt (sub_pos.mpr hb1).le]; exact hy) hz''
  have hbound := compare_block hg.one stop ho hs (fun i _ => hc.2 i) hr rfl hz'
  unfold excess mass at hbound
  rw [G_eval hbp.le hr₀]
  dsimp only at hshift ⊢
  linarith only [hshift,hbound]

theorem F_dichotomy (ho : Odd m) (hl : Locate m) (hd : Decrease m)
    (hg : Window m Λ) (stop : Stop Λ) (ht : slope m θ t)
    (hθ : Finterval m θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hp : V (m+2) ≤ W f) :
    (majority (m+2) f ∧ W f = V (m+2)) ∨ W f < J m θ t := by
  have hm := M_pos (show 0 < m+2 by omega)
  have hw : 0 < W f := lt_of_lt_of_le (sq_pos_of_pos hm) hp
  have hw' : M (m+2) ≤ √(W f) := Real.le_sqrt_of_sq_le hp
  have hu : 0 ≤ u m := by unfold u; positivity
  have hcap : cap (direction f) (u m / M (m+2)) := by
    intro i
    rw [direction, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right ((hc i).trans hθ.2.le) (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left hu hm hw')
  obtain ⟨ha,he⟩ := normalize hw
  rcases separate hl hd ha hcap hf (hw'.trans he.ge) with ⟨_,hmaj,hv⟩|⟨s,hs,hlo⟩
  · left
    refine ⟨hmaj, ?_⟩
    rw [V, ← hv, he, Real.sq_sqrt hw.le]
  right
  have hb : cutoff m * M (m+2) ≤ mass s (coeff f) := by
    rw [scale_mass s hw]
    exact mul_le_mul hlo hw' hm.le (show 0 ≤ mass s (direction f) by unfold mass; positivity)
  have hc' : mass s (coeff f) ≤ m*θ := by
    have aux := active_cap s hc
    rw [hs] at aux
    exact aux
  have hx0 := lt_of_lt_of_le (mul_pos (cutoff_pos ho) hm) hb
  obtain ⟨x,⟨_,he'⟩,_⟩ := invert_corr ho hx0 (hc'.trans_lt
    (mul_lt_mul_of_pos_left hθ.2 (Nat.cast_pos.mpr ho.pos)))
  have hxl : Λ ≤ x := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left (response_increasing h).le (by positivity : (0:ℝ) ≤ m)
    linarith only [window_near ho x (hb.trans he'.ge),hg.distance,h']
  have hlt : tail (coeff f) s < R m x := by
    rcases (show 0 ≤ tail (coeff f) s by unfold tail; positivity).eq_or_lt with h|h
    · rw [← h]; exact R_positive _ _
    have ha' := (probe_le s x hf).trans_lt (probe_compare hg.one stop ho hs h hxl he')
    exact lt_of_add_lt_add_right ha'
  have hsq := (sq_lt_sq₀ (show 0 ≤ tail (coeff f) s by unfold tail; positivity)
    ((show 0 ≤ tail (coeff f) s by unfold tail; positivity).trans hlt.le)).mpr hlt
  have hm' := (corr_increasing ho).monotone
  have hi := square_increment (θ := θ) ho (he'.le.trans (hc'.trans ht.2.ge))
    (fun z hz => (hg.small z ((hb.trans he'.ge).trans (hm' hz.1))).trans hθ.1)
  rw [he', ht.2] at hi
  unfold tail at hsq
  rw [Real.sq_sqrt (by positivity)] at hsq
  unfold W normSq J
  rw [← s.sum_add_sum_compl]
  unfold mass at hi
  linarith only [hi, hsq, active_bound s hc]

end SmallCaps
