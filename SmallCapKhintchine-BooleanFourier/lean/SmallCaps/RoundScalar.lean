import SmallCaps.FiveBits

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

/- The scalar inequality in the two-frequency argument of Ky, with a
   slightly smaller quadratic term that has an elementary calculus proof. -/

def curvature (z : ℝ) := 2-π*z+π/3*(2*z^2-1)

theorem curvature_direction (hu : x ≤ 1) (hv : y ≤ x)
    (hx : 0 ≤ curvature x) : 0 ≤ curvature y := by
  have hl : curvature 1 < 0 := by unfold curvature; linarith only [pi_gt_three]
  have hh : x < 1 := lt_of_le_of_ne hu (by rintro rfl; exact hl.not_ge hx)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  have h₁ := mul_nonneg (sub_nonneg.mpr (hv.trans hu)) hx
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hl.le
  unfold curvature at *
  linarith only [h₁,h₂,mul_nonneg pi_pos.le
    (mul_nonneg (sub_nonneg.mpr hv)
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hv.trans hu))))]

def first (x : ℝ) := 2*x - π*sin x + π/3*sin x*cos x

theorem first_deriv (y : ℝ) : HasDerivAt first (curvature (cos y)) y := by
  have hs := hasDerivAt_sin y
  convert (((hasDerivAt_id' y).const_mul 2).fun_sub (hs.const_mul π)).fun_add
    ((hs.const_mul (π/3)).fun_mul (hasDerivAt_cos y)) using 1 <;> try rfl
  dsimp [curvature]
  linarith only [congrArg (fun z => π*z) (sin_sq_add_cos_sq y)]

theorem first_le (hx : 0 ≤ x) (hy : x ≤ π/2) : first x ≤ 0 := by
  have hc : Continuous first := continuous_iff_continuousAt.mpr fun y =>
    (first_deriv y).continuousAt
  rcases le_or_gt 0 (curvature (cos x)) with h|h
  · have hm : MonotoneOn first (Set.Icc x (π/2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        (fun z _ => (first_deriv z).differentiableAt.differentiableWithinAt)
      intro z hz
      obtain ⟨a,b⟩ := Set.mem_Icc.mp (interior_subset hz)
      rw [(first_deriv z).deriv]
      exact curvature_direction (cos_le_one _) (cos_le_cos_of_nonneg_of_le_pi hx
        (by linarith only [b,pi_pos]) a) h
    have hz : first (π/2) = 0 := by simp [first];ring
    exact (hm (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy).trans_eq hz
  have hm : AntitoneOn first (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun z _ => (first_deriv z).differentiableAt.differentiableWithinAt)
    intro z hz
    obtain ⟨a,b⟩ := Set.mem_Icc.mp (interior_subset hz)
    rw [(first_deriv z).deriv]
    exact le_of_not_gt fun hc => h.not_ge (curvature_direction (cos_le_one _)
      (cos_le_cos_of_nonneg_of_le_pi a (by linarith only [hy,pi_pos]) b) hc.le)
  exact (hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx).trans_eq (by simp [first])

def scalarCost (x : ℝ) := x^2 - π^2/4 + π*cos x - π/6*cos x^2

theorem cost_small (hx : 0 ≤ x) (hy : x ≤ π/2) : 0 ≤ scalarCost x := by
  have hd (z : ℝ) : HasDerivAt scalarCost (first z) z := by
    have h := hasDerivAt_cos z
    convert (((((hasDerivAt_id' z).fun_pow 2).sub_const (π^2/4)).fun_add
      (h.const_mul π)).fun_sub ((h.fun_pow 2).const_mul (π/6))) using 1 <;> try rfl
    norm_num [first]
    ring
  have hm : AntitoneOn scalarCost (Set.Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    exact first_le (interior_subset hz).1 (interior_subset hz).2
  have h : scalarCost (π/2) = 0 := by simp [scalarCost];ring
  exact h.symm.le.trans (hm ⟨hx,hy⟩ (Set.right_mem_Icc.mpr (by positivity)) hy)

theorem cost_all (x : ℝ) : π^2/4 - π*cos x + π/6*cos x^2 ≤ x^2 := by
  have hc : cos |x|=cos x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,cos_neg]
  rw [← hc,← sq_abs x]
  rcases le_total |x| (π/2) with h|h
  · have h₁ := cost_small (abs_nonneg _) h
    unfold scalarCost at h₁
    linarith only [h₁]
  let z := |x|-π/2
  have hz : 0 ≤ z := sub_nonneg.mpr h
  have he : |x|=z+π/2 := by unfold z;ring
  rw [he,cos_add_pi_div_two]
  have hy : |sin z| ≤ z := abs_sin_le_abs.trans_eq (abs_of_nonneg hz)
  have hs := (sq_le_sq₀ (abs_nonneg _) hz).mpr hy
  rw [sq_abs] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy) pi_pos.le,
    mul_le_mul_of_nonneg_right (show π ≤ 6 by linarith only [pi_lt_four]) (sq_nonneg (sin z))]

def price (x : ℝ) := min (x^2) ((|x|-1)^2)

theorem price_trig (x : ℝ) :
    π^2/4 - π*cos (x*(2*π)) + π/6*cos (x*(2*π))^2 ≤ 4*π^2*price x := by
  rw [price,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (by linarith only [cost_all (x*(2*π))]) ?_
  have h := cost_all ((|x|-1)*(2*π))
  have he : cos ((|x|-1)*(2*π))=cos (x*(2*π)) := by
    rw [sub_mul,one_mul,cos_sub_two_pi]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,neg_mul,cos_neg]
  rw [he] at h
  linarith only [h]


theorem rounded (x : ℝ) : ∃ z : ℝ, (z = 0 ∨ z = 1 ∨ z = -1) ∧ price x = (x-z)^2 := by
  rcases le_total (x^2) ((|x|-1)^2) with h|h
  · exact ⟨0,Or.inl rfl,by rw [price,min_eq_left h,sub_zero]⟩
  rw [price,min_eq_right h]
  rcases le_total 0 x with hx|hx
  · exact ⟨1,Or.inr (Or.inl rfl),by rw [abs_of_nonneg hx]⟩
  exact ⟨-1,Or.inr (Or.inr rfl),by rw [abs_of_nonpos hx];ring⟩

theorem price_pair (hx : 1/2 ≤ |x-y|) (hy : |x-y| ≤ 2*p) (hp : p ≤ 1/2) :
    2*(1/2-p)^2 ≤ price x+price y := by
  obtain ⟨u,hu,he⟩ := rounded x
  obtain ⟨w,hw,hf⟩ := rounded y
  have hl : 1-2*p ≤ |(x-u)-(y-w)| := by
    by_cases hh : u=w
    · rw [hh,sub_sub_sub_cancel_right]
      linarith only [hx,hy]
    have hn : 1 ≤ |u-w| := by
      rcases hu with h|h|h <;> rcases hw with g|g|g <;> rw [h,g] at hh ⊢ <;> first | exact (hh rfl).elim | norm_num
    have ht := abs_sub (x-y) ((x-u)-(y-w))
    rw [show x-y-((x-u)-(y-w))=u-w by ring] at ht
    linarith only [hn,ht,hy]
  have hs := (sq_le_sq₀ (show 0 ≤ 1-2*p by linarith) (abs_nonneg _)).mpr hl
  rw [sq_abs] at hs
  rw [he,hf]
  linarith only [hs,sq_nonneg ((x-u)+(y-w))]

theorem price_floor (hi : 1/4 ≤ |d i|) (hc : |d i| ≤ p) (hp : p ≤ 1/2) :
    (1/2-p)^2 ≤ E (fun x => price (lin d x)) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [E_pair i,← E_const n (2*(1/2-p)^2)]
  apply E_le
  intro x
  have h : |lin d x-lin d (flip i x)| =2* |d i| := by
    rw [flip_lin,abs_mul,abs_mul,show |X x i| =1 by unfold X;split <;> norm_num,mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact price_pair (by rw [h];linarith) (by rw [h];linarith) hp

theorem price_quartic (x : ℝ) : x^2-(27/16)*x^4 ≤ price x := by
  have h := quartic_loss (show (0:ℝ) < 1 by norm_num) (abs_nonneg x)
    (by norm_num : (0:ℝ) ≤ 2) le_rfl
  rw [one_pow,div_one,show |x|^4=x^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]] at h
  exact le_min (sub_le_self _ (by positivity)) (by linarith only [h,sq_abs x])

end SmallCaps.Large

