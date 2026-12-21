import SmallCaps.GridGamma

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

theorem after_lim (hx : 0 ≤ x) : Tendsto (after x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with h|h
  · apply tendsto_const_nhds.congr'
    filter_upwards with i
    simp [← h,after]
  have ht : Tendsto (fun m : ℕ => 1+2*m*x) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_mul_const h)
  exact tendsto_const_nhds.div_atTop ht

theorem j_lim (ht : Tendsto tₙ F (𝓝 0)) (hn : ∀ᶠ i in F, 0 ≤ tₙ i) :
    Tendsto (fun i => J (tₙ i)) F (𝓝 0) := by
  have h := ht.div_const 2
  rw [zero_div] at h
  exact squeeze_zero' (hn.mono fun _ hi => (j_range hi).1) (hn.mono fun _ hi => (j_range hi).2) h

theorem slack_after (hx : 0 ≤ x) :
    Tendsto (fun m => slack (after x m)) atTop (𝓝 0) := by
  have h := ((after_lim hx).div_const 4).sub
    (j_lim (after_lim hx) (Eventually.of_forall (after_nn hx)))
  rw [zero_div,sub_zero] at h
  exact h

theorem after_gap (hx : 0 ≤ x) (h : x ≤ y) (m : ℕ) :
    0 ≤ (slack y-slack x)-(slack (after y m)-slack (after x m)) ∧
    (slack y-slack x)-(slack (after y m)-slack (after x m)) ≤
      y^2/4*((y-x)-(after y m-after x m)) := by
  have hy := hx.trans h
  induction m with
  | zero => simp [after_zero]
  | succ m ih =>
    rw [after_step hx,after_step hy]
    have he := step_gap (after_nn hx m) (after_mono hx h m) (after_le hy m)
    constructor <;> linarith only [he.1,he.2,ih.1,ih.2]

theorem slack_diff (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ slack y-slack x ∧ slack y-slack x ≤ y^2/4*(y-x) := by
  have hy := hx.trans h
  have h1 := ((slack_after hy).sub (slack_after hx)).const_sub (slack y-slack x)
  have h2 := (((after_lim hy).sub (after_lim hx)).const_sub (y-x)).const_mul (y^2/4)
  rw [sub_zero,sub_zero] at h1 h2
  exact ⟨ge_of_tendsto h1 (Eventually.of_forall fun m => (after_gap hx h m).1),
    le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m => (after_gap hx h m).2)⟩

theorem j_diff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |J x-J y-(x-y)/4| ≤ ((x+y)^2/4)*|x-y| := by
  have hd {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
      |J a-J b-(a-b)/4| ≤ ((a+b)^2/4)*|a-b| := by
    have hh := slack_diff ha h
    rw [show J a-J b-(a-b)/4=slack b-slack a by unfold slack; ring,abs_of_nonneg hh.1,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact hh.2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (ha.trans h) (le_add_of_nonneg_left ha) _) (by norm_num))
      (sub_nonneg.mpr h))
  rcases le_total x y with h|h
  · exact hd hx h
  rw [show J x-J y-(x-y)/4= -(J y-J x-(y-x)/4) by ring,abs_neg,add_comm x,abs_sub_comm x]
  exact hd hy h

theorem curve_pos (o : Bool) (x : ℝ) : 0 < curve o x := mul_pos c_bounds.2.2 (exp_pos _)

theorem curve_lim (o : Bool) (ht : Tendsto tₙ F (𝓝 0)) (hn : ∀ᶠ i in F, 0 ≤ tₙ i) :
    Tendsto (fun i => curve o (tₙ i)) F (𝓝 c₀) := by
  have h := ((j_lim ht hn).const_mul (-QI.sign o)).rexp.const_mul c₀
  rw [mul_zero,exp_zero,mul_one] at h
  exact h

end SmallCaps.Grid

