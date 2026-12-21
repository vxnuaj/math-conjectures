import SmallCaps.WidthLocalization
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace SmallCaps
open Real Finset Filter Topology

def millsTest (x : ℝ) := (10*x + 18)/(10*x^2+18*x+15)

theorem mills_lower (t : ℝ) (ht : 0 ≤ t) :
    2*φ t*millsTest t ≤ 1-response t := by
  let f := fun z => response z + 2*φ z*millsTest z
  have hd : ∀ z : ℝ, 0 ≤ z →
      HasDerivAt f (2*φ z*(50*z^2-90*z+51)/(10*z^2+18*z+15)^2) z := by
    intro z hz
    have hp : 0 < 10*z^2+18*z+15 := by positivity
    have d := hasDerivAt_id' z
    have hr := ((d.const_mul 10).add_const 18).div
      (((((d.fun_pow 2).const_mul 10).fun_add (d.const_mul 18))).add_const 15) hp.ne'
    have h := (response_deriv z).fun_add (((φ_deriv z).const_mul 2).mul hr)
    convert h using 1 <;> try rfl
    simp only [Pi.div_apply]
    push_cast
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro z hz; exact (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(hd z (interior_subset hz)).deriv]
    have hq : 0 ≤ 50*z^2 - 90*z + 51 := by nlinarith [sq_nonneg (10*z-9)]
    have := φ_pos z
    positivity
  have hl : Tendsto φ atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide) (α := ℝ)).atTop_div_const
        (by norm_num : (0:ℝ)<2))
    unfold φ
    simpa only [Function.comp_def, φ, neg_div, zero_div] using (h.div_const (√(2*π)))
  have hu : Tendsto (fun z => 1+4*φ z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hl.const_mul 4)
  have hf : f t ≤ 1 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hu
    filter_upwards [eventually_ge_atTop t] with z hz
    have hn := ht.trans hz
    refine (hm ht hn hz).trans ?_
    have h : millsTest z ≤ 2 := by
      unfold millsTest
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    unfold f
    linarith only [response_lt z,mul_le_mul_of_nonneg_left h (φ_pos z).le]
  unfold f at hf
  linarith


variable {m j : ℕ} {ε C : ℝ}

/-! Both central slices matter in the explicit lower bound. -/

theorem central_deficit (ho : Odd m) (hsize : 19 ≤ m) (z : ℝ) :
    19/10 * u m * (1-response z) ≤ m*u m - corr m z := by
  let F := fun y : ℝ => |y| - |y| * response (z*|y|)
  have e : (m:ℝ)*u m - corr m z = bin m F / 2^m := by
    rw [← walk_law, ← walk_mean ho]
    simp only [corr, E, F, sum_sub_distrib, sub_div]
  rw [e]
  obtain ⟨l,rfl⟩ := ho
  let g (j : ℕ) := ((2*l+1).choose j:ℝ) * F (2*j-((2*l+1:ℕ):ℝ))
  have hf : ∀ j, 0 ≤ g j := by
    intro i
    unfold g F
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (mul_le_of_le_one_right (abs_nonneg _) (response_lt _).le))
  have hsub : ({l,l+1} : Finset ℕ) ⊆ range (2*l+1+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have h : (∑ j ∈ ({l,l+1} : Finset ℕ), g j) ≤ bin (2*l+1) F :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
  have hc : (2*l+1).choose (l+1) = (2*l+1).choose l := by
    rw [← Nat.choose_symm (show l ≤ 2*l+1 by omega), show 2*l+1-l=l+1 by omega]
  have hm : 19/10*((2*l).choose l : ℝ) ≤ ((2*l+1).choose l : ℝ) := by
    have he := Nat.add_one_mul_choose_eq (2*l) l
    rw [hc] at he
    have h₀ : 19*(2*l).choose l ≤ 10*(2*l+1).choose l := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < l+1 by omega)
      rw [mul_assoc 10,← he,← mul_assoc,mul_right_comm 19]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₁ : 19*((2*l).choose l:ℝ) ≤ 10*((2*l+1).choose l:ℝ) := by exact_mod_cast h₀
    linarith
  rw [sum_pair (by omega : l ≠ l+1)] at h
  unfold g at h
  rw [hc] at h
  have he : F (2*l-((2*l+1:ℕ):ℝ)) = 1-response z := by
    unfold F
    push_cast
    rw [show 2*(l:ℝ)-(2*l+1) = -1 by ring]
    simp
  have he' : F (2*((l+1:ℕ):ℝ)-((2*l+1:ℕ):ℝ)) = 1-response z := by
    unfold F
    push_cast
    rw [show 2*((l:ℝ)+1)-(2*l+1) = 1 by ring]
    simp
  rw [he,he'] at h
  rw [u,show (2*l+1)/2=l by omega,show 2*l+1-1=2*l by omega,pow_succ]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (response_lt z).le)]

theorem reverse_mills (ho : Odd m) (hC : large ≤ C) :
    R m C ≤ 2*C*(m*u m - corr m C) := by
  have he' (f g : Cube m → ℝ) : E f - E g = E (fun x => f x-g x) := by
    simp only [E,sum_sub_distrib,sub_div]
  rw [R,← walk_mean ho,corr,he',← E_mul,← E_mul]
  apply E_le
  intro x
  have hx : 1 ≤ |walk x| := by rw [walk_eq]; exact block_gap (by simpa) _ _
  let y := C*|walk x|
  have hy : 4 ≤ y := (show 4 ≤ C from hC).trans
    (le_mul_of_one_le_right (large_pos.trans_le hC).le hx)
  have hp : 0 < y := by linarith
  have hm : 1 ≤ 2*y*millsTest y := by
    unfold millsTest
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [hy]
  have h := mul_le_mul_of_nonneg_left (mills_lower y hp.le) hp.le
  have he : φ (C*walk x) = φ y := by simp [φ,y,mul_pow]
  rw [he]
  apply (le_mul_of_one_le_right (show 0 ≤ 2*φ y by have := φ_pos y; positivity) hm).trans
  change 2*φ y*(2*y*millsTest y) ≤ 2*C*(|walk x|-|walk x| *response y)
  have he' : 2*C*(|walk x|-|walk x| *response y) = 2*y*(1-response y) := by unfold y; ring
  rw [he']
  linarith only [h]

theorem Band.half_gap (w : Band m j ε) : V m - V j ≤ ε/2 * u m^2 := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, j = m+2*d := by
    obtain ⟨k,hk⟩ := w.left
    obtain ⟨l,hl⟩ := w.right
    have := w.order
    exact ⟨l-k,by omega⟩
  have h := w.span
  rw [hd] at h
  push_cast at h
  have hc : (d:ℝ) ≤ ε/2*m := by linarith only [h]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr w.left.pos
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  rw [hd]
  apply (walk_gap_steps w.left d).trans
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg (M m))).trans
  rw [← V, V_formula]
  exact le_of_eq (by ring)

theorem Band.size_nineteen (w : Band m j ε) : 19 ≤ m := by
  have h : (m:ℝ)+2 ≤ j := by exact_mod_cast w.order
  have hm : (19:ℝ) ≤ m := by
    linarith only [h,w.span,mul_le_mul_of_nonneg_right w.small (Nat.cast_nonneg (α:=ℝ) m)]
  exact_mod_cast hm

end SmallCaps
