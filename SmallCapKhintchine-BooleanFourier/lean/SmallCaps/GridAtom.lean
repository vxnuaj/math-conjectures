import SmallCaps.GridAbsolute

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def hit (β : Fin n → ℕ) (w : Vec n) (x : Cube n) :=
  if lin (coeffs β) x=0 then lin w x else 0

def hitCf (β : Fin n → ℕ) (w : Vec n) (u : ℝ) :=
  E (fun x => if lin (coeffs β) x=0 then cos (lin w x*u) else 0)

theorem hit_eq (hp : phaseParity false (lift β)) (w : Vec n) (u : ℝ) :
    hitCf β w u = (avg (wave β w u)+avg (wave β w (-u)))/2 := by
  have h := atom hp (fun x => cos (lin w x*u))
  rw [row_eq] at h
  have hi (a) : Intg (wave β w a) := intg_of_cont (QI.shifted_cont _ _)
  rw [hitCf,← h.eq,← avg_add (hi u) (hi (-u)),div_eq_inv_mul,← avg_mul]
  apply avg_eq
  intro t _
  rw [wave,wave,QI.shifted_E,QI.shifted_E,← E_add,← E_mul]
  congr 1
  funext x
  rw [QI.lin_scaled,QI.lin_scaled,neg_mul,← sub_eq_add_neg,cos_add,cos_sub,mul_comm u]
  ring

def trans (G : Cube n → ℝ) (u : ℝ) := E (fun x => kernel (G x) u)
def diff (β : Fin n → ℕ) (w : Vec n) (u : ℝ) :=
  √(size β:ℝ)*trans (hit β w) u-c₀*trans (lin w) u

theorem trans_int (G : Cube n → ℝ) : Integrable (trans G) :=
  E_integrable (fun x => kernel (G x)) (fun _ => kernel_int _)

theorem trans_eq (G : Cube n → ℝ) :
    (∫ u, trans G u) = mass*E (fun x => |G x|) := by
  unfold trans
  rw [integral_E (fun x => kernel (G x)) (fun _ => kernel_int _)]
  simp_rw [kernel_eq,E_mul]

theorem mean_div (G : Cube n → ℝ) (u : ℝ) :
    E G/u=E (fun x => G x/u) := by
  rw [E,E,← sum_div,div_right_comm]

theorem trans_formula (w : Vec n) (u : ℝ) : trans (lin w) u = (1-cubeCos w u)/u^2 := by
  rw [trans,cubeCos,← E_const n 1,← E_sub,mean_div]
  rfl

theorem trans_hit (β : Fin n → ℕ) (w : Vec n) (u : ℝ) :
    trans (hit β w) u=(hitCf β w 0-hitCf β w u)/u^2 := by
  rw [trans,hitCf,hitCf,← E_sub,mean_div]
  congr 1
  funext x
  by_cases h : lin (coeffs β) x=0 <;> simp [kernel,hit,h]

theorem diff_int (β : Fin n → ℕ) (w : Vec n) : Integrable (diff β w) :=
  ((trans_int _).const_mul _).sub ((trans_int _).const_mul _)

theorem diff_eq (β : Fin n → ℕ) (w : Vec n) :
    (∫ u, diff β w u)=mass*(√(size β:ℝ)*atomMean β w-c₀*moment w) := by
  have hh : E (fun x => |hit β w x|)=atomMean β w := by
    unfold hit atomMean
    congr 1
    funext x
    split <;> simp
  unfold diff
  rw [integral_sub ((trans_int _).const_mul _) ((trans_int _).const_mul _),
    integral_const_mul,integral_const_mul,trans_eq,trans_eq,hh,moment]
  ring


theorem trans_bound (hw : normSq w ≤ 1) (u : ℝ) :
    |trans (lin w) u| ≤ 3*QI.bump u := by
  apply (abs_mean _).trans
  apply le_trans (E_le (fun x => kernel_bound (lin w x) u))
  simp_rw [mul_comm (2+_) (QI.bump u),E_mul,E_add,E_const,mean_square]
  linarith only [mul_le_mul_of_nonneg_left hw (QI.bump_pos u).le]

theorem trans_paid (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1)
    (u : ℝ) : √(size β:ℝ)*|trans (hit β w) u| ≤ 5760*QI.bump u := by
  apply le_trans (mul_le_mul_of_nonneg_left (abs_mean _) (sqrt_nonneg _))
  have h (x : Cube n) : |kernel (hit β w x) u| ≤ 2*QI.bump u*
      (caper (lin w x)*QI.bump (lin (coeffs β) x)) := by
    unfold hit
    by_cases he : lin (coeffs β) x=0
    · rw [if_pos he,he,show QI.bump 0=1 by norm_num [QI.bump],mul_one]
      apply (kernel_bound _ _).trans
      have h1 : 2+lin w x^2 ≤ 2*caper (lin w x) := by
        unfold caper
        linarith only [QI.add_exp (lin w x),sq_nonneg (lin w x)]
      linarith only [mul_le_mul_of_nonneg_right h1 (QI.bump_pos u).le]
    rw [if_neg he,show kernel 0 u=0 by simp [kernel],abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (QI.bump_pos _).le)
      (mul_nonneg (caper_pos _).le (QI.bump_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left (E_le h) (sqrt_nonneg _))
  rw [E_mul]
  linarith only [mul_le_mul_of_nonneg_right (exp_bound hk hu hw) (QI.bump_pos u).le]

theorem diff_bound (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1) (u : ℝ) :
    ‖diff β w u‖ ≤ 6000*QI.bump u := by
  rw [Real.norm_eq_abs,diff]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos c_bounds.2.2,abs_of_nonneg (sqrt_nonneg _)]
  linarith only [trans_paid hk hu hw u,trans_bound hw u,
    mul_le_of_le_one_left (abs_nonneg (trans (lin w) u)) c_bounds.2.1,QI.bump_pos u]


variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}

theorem Chain.hit_lim [F.IsCountablyGenerated] (Hc : Chain bq W F)
    (hp : ∀ᶠ i in F, phaseParity false (lift (bq i))) (u : ℝ) :
    Tendsto (fun i => √(size (bq i):ℝ)*hitCf (bq i) (W i) u-c₀*cubeCos (W i) u)
      F (𝓝 0) := by
  have h := ((Hc.wave_lim u).add (Hc.wave_lim (-u))).div_const 2
  rw [add_zero,zero_div] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  rw [hit_eq hi,cubeCos_even]
  ring

theorem Chain.diff_lim [F.IsCountablyGenerated] (Hc : Chain bq W F)
    (hp : ∀ᶠ i in F, phaseParity false (lift (bq i))) (u : ℝ) :
    Tendsto (fun i => diff (bq i) (W i) u) F (𝓝 0) := by
  have h := ((Hc.hit_lim hp 0).sub (Hc.hit_lim hp u)).div_const (u^2)
  rw [sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards with i
  rw [diff,trans_hit,trans_formula,cubeCos_zero]
  ring

/-- Local limit with a varying absolute perturbation. The ambient
dimension and the distribution of the direction may both vary. -/
theorem Chain.atom_lim [F.IsCountablyGenerated] (Hc : Chain bq W F)
    (hp : ∀ᶠ i in F, phaseParity false (lift (bq i))) :
    Tendsto (fun i => √(size (bq i):ℝ)*atomMean (bq i) (W i)-c₀*moment (W i))
      F (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun i => diff (bq i) (W i)) (f := fun _ => (0:ℝ)) (l := F)
    (fun u => 6000*QI.bump u)
    (Eventually.of_forall fun _ => (diff_int _ _).aestronglyMeasurable)
    (by
      filter_upwards [Hc.pos,Hc.load,Hc.unit] with i hi hu hw
      exact Eventually.of_forall fun u => diff_bound hi hu hw u)
    (bump_int.const_mul _) (Eventually.of_forall (Hc.diff_lim hp))
  rw [integral_zero] at h
  have hh := h.div_const mass
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards with i
  rw [diff_eq,mul_div_cancel_left₀ _ mass_pos.ne']

end SmallCaps.Grid

