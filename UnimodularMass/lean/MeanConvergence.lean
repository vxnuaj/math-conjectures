import LawTail
noncomputable section
open Finset Matrix Real Filter
open scoped Topology
namespace Mass.Rays
open Discrete
variable {p : ℤ → ℝ} {P : ℕ → Law}

theorem commonTail (hp : Prob p)
    (lim : ∀ x, Tendsto (fun k => (P k).p x) atTop (𝓝 (p x))) :
    ∃ (c : ℤ) (t : ℝ), 0 < t ∧ ∀ᶠ k in atTop, ∀ x : ℤ,
      (P k).p x ≤ 2 * exp (-t * |(x:ℝ)-c|) := by
  have ne : ∃ c, 0 < p c := by
    by_contra! e
    have h (c) : p c = 0 := le_antisymm (e c) (hp.nn c)
    have a := hp.norm.tsum_eq
    simp [h] at a
  obtain ⟨c,pos⟩ := ne
  have l : Tendsto (fun r : ℤ => p (c-r)) atTop (𝓝 0) :=
    hp.norm.summable.tendsto_cofinite_zero.comp
      ((show Function.Injective (fun r : ℤ => c-r) from sub_right_injective).tendsto_cofinite.mono_left
        atTop_le_cofinite)
  have u : Tendsto (fun r : ℤ => p (c+r)) atTop (𝓝 0) :=
    hp.norm.summable.tendsto_cofinite_zero.comp
      ((show Function.Injective (fun r : ℤ => c+r) from fun _ _ => add_left_cancel).tendsto_cofinite.mono_left
        atTop_le_cofinite)
  have tp : 0 < p c / 2 := by positivity
  obtain ⟨r,rp,left,right⟩ := ((eventually_gt_atTop (0:ℤ)).and
    ((l.eventually_lt_const tp).and (u.eventually_lt_const tp))).exists
  have tr : 0 < (r:ℝ) := by exact_mod_cast rp
  have tl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨c,log 2 / r,div_pos tl tr,?_⟩
  filter_upwards [(lim c).eventually_const_lt pos,
    (lim (c-r)).eventually_lt ((lim c).div_const 2) left,
    (lim (c+r)).eventually_lt ((lim c).div_const 2) right] with k a b d
  exact tailLaw _ rp a b d (div_pos tl tr) (div_mul_cancel₀ _ tr.ne')

theorem integrableBound (c : ℤ) {t : ℝ} (ht : 0 < t) (x : ℤ) :
    |(x:ℝ)| * (2 * exp (-t * |(x:ℝ)-c|)) ≤
    2*(|(c:ℝ)|+2/t)*exp (-(t/2) * |(x:ℝ)-c|) := by
  let u := t/2
  let a := |(x:ℝ)-c|
  have h : 0 ≤ u*a := mul_nonneg (by unfold u; positivity) (abs_nonneg _)
  have c1 := le_mul_of_one_le_right (abs_nonneg (c:ℝ)) (one_le_exp_iff.mpr h)
  have s : a ≤ 2/t*exp (u*a) := by
    have e := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (u*a))
    exact le_trans (le_of_eq (show a = 2/t*(u*a) by unfold u; field_simp)) <|
      mul_le_mul_of_nonneg_left e (by positivity)
  have b : |(x:ℝ)| ≤ (|(c:ℝ)|+2/t)*exp (u*a) := by
    rw [add_mul]
    have g : |(x:ℝ)| ≤ a+|(c:ℝ)| := by
      simpa only [sub_zero] using abs_sub_le (x:ℝ) c 0
    linarith
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 2*exp (-t * |(x:ℝ)-c|))).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,mul_comm (|(c:ℝ)|+2/t),show
    u*a + -t*|(x:ℝ)-c| = -(t/2)*|(x:ℝ)-c| by unfold u a; ring]

theorem convergeMean (hp : Prob p)
    (lim : ∀ x, Tendsto (fun k => (P k).p x) atTop (𝓝 (p x))) :
    Tendsto (fun k => (P k).mean) atTop (𝓝 (∑' x : ℤ, (x:ℝ)*p x)) := by
  obtain ⟨c,t,ht,ev⟩ := commonTail hp lim
  apply tendsto_tsum_of_dominated_convergence
    ((discreteLaplace c (t/2) (by positivity)).summable.mul_left (2*(|(c:ℝ)|+2/t)))
    (fun x => (lim x).const_mul (x:ℝ))
  filter_upwards [ev] with k hk x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((P k).nonneg x)]
  exact (mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)).trans (integrableBound c ht x)
end Mass.Rays
