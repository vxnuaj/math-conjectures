import EvenKhintchine.Jump

noncomputable section
namespace EK.Transition
open Real Filter Topology Set

variable {ι : Type*} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ} {a : ∀ i, Pattern (n i)}
  {p s : ℝ} {k : ℕ}

theorem amp_limit (h0 : ∀ᶠ i in L, 0 < (a i).w)
    (hw : Tendsto (fun i => (a i).w) L (𝓝 0)) (hs : ∀ᶠ i in L, phase (n i) k = s) :
    Tendsto (fun i => (a i).amp k / (a i).w) L (𝓝 (s*((center k)^2/2))) := by
  refine by_error tendsto_const_nhds (negligible (g:=fun i => (a i).w * (center k)^4) ?_
    (by simpa using hw.mul_const ((center k)^4)))
  filter_upwards [h0,hs] with i hi hi'
  rw [← hi',div_sub' hi.ne',abs_div,abs_of_pos hi,div_le_iff₀ hi]
  convert! (a i).amp_quadratic k using 2 <;> ring

theorem piece_limit (hn : Tendsto n L atTop) (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3)
    (hr : Tendsto r L (𝓝 p)) (h0 : ∀ᶠ i in L, 0 < (a i).w)
    (hw : Tendsto (fun i => (a i).w) L (𝓝 0)) (hs : ∀ᶠ i in L, phase (n i) k = s) :
    Tendsto (fun i => (a i).piece k (r i) / (a i).w) L
      (𝓝 (area * (Minor.wt p (center k) * (s*((center k)^2/2))))) := by
  have hc : 0 < center k := by linarith [center_ge k]
  have ht : Tendsto (fun i => Minor.wt (r i) (center k)) L (𝓝 (Minor.wt p (center k))) :=
    (show Continuous (fun p => Minor.wt p (center k)) from by
      unfold Minor.wt;fun_prop (disch := exact hc.ne')).continuousAt.tendsto.comp hr
  refine by_error ((J_limit.comp hn).mul (ht.mul (amp_limit h0 hw hs)))
    (negligible (g:=fun i => 9*errK k 1 / √(n i)*drift) ?_
      (by simpa using ((scale_top hn).const_div_atTop (9*errK k 1)).mul_const drift))
  filter_upwards [hn.eventually (eventually_ge_atTop 4),hp,h0,hw.eventually
    (ge_mem_nhds zero_lt_one)] with i hi hp' hi' hw'
  rw [Function.comp_apply,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hi',
    div_le_iff₀ hi']
  exact ((a i).piece_error hi hp' hw' k).trans_eq (by ring)

theorem wt_three (x : ℝ) (hx : 0 < x) : Minor.wt 3 x = (x^4)⁻¹ := by
  rw [Minor.wt,show (-1:ℝ)-3=-(↑(4:ℕ):ℝ) by norm_num,rpow_neg hx.le,rpow_natCast]

theorem full_tail_limit (hn : Tendsto n L atTop) (ho : ∀ᶠ i in L, Odd (n i))
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) (hr : Tendsto r L (𝓝 3))
    (h0 : ∀ᶠ i in L, 0 < (a i).w) (hw : Tendsto (fun i => (a i).w) L (𝓝 0)) :
    Tendsto (fun i => (a i).tail 0 (r i) / (a i).w) L (𝓝 (-A 3)) := by
  let f i k := (a i).piece k (r i) / (a i).w
  let g (k : ℕ) := (area/2)*((-1:ℝ)^(k+1)/(center k)^2)
  have h1 (k) : Tendsto (fun i => f i k) L (𝓝 (g k)) := by
    have hc : 0 < center k := by linarith [center_ge k]
    convert! piece_limit hn hp hr h0 hw (ho.mono fun i hi => phase_odd hi k) using 2
    rw [wt_three _ hc]
    unfold g;field_simp
  have h2 : ∀ᶠ i in L, ∀ k, ‖f i k‖ ≤ seriesDom k * moderate := by
    have hB := hw.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [big_length hn hB,h0,hr.eventually
      (le_mem_nhds (show (5:ℝ)/2 < 3 by norm_num))] with i hi hi' hp' k
    rw [norm_eq_abs]
    unfold f
    rw [abs_div,abs_of_pos hi',div_le_iff₀ hi']
    exact ((a i).piece_relative hi hp' k).trans_eq (by ring)
  have h := tendsto_tsum_of_dominated_convergence (f:=f) (g:=g)
    (dom_sum.mul_right moderate) h1 h2
  have hg : HasSum g (-A 3) := by
    have ht := (hasSum_nat_add_iff' 1).mpr alternating_two
    simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_mul,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero,sub_zero] at ht
    rw [A3,show -(area/24)=area/2*(-1/12) by ring]
    exact ht.mul_left _
  rw [hg.tsum_eq] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  have hh := ((a i).tail_sum hi.1 0).div_const (a i).w
  simp only [zero_add] at hh
  exact hh.tsum_eq

theorem pad_tail_lower (hn : Tendsto n L atTop) (he : ∀ᶠ i in L, Even (n i))
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) (h0 : ∀ᶠ i in L, 0 < (a i).w)
    (hw : Tendsto (fun i => (a i).w) L (𝓝 0)) :
    ∀ᶠ i in L, (a i).piece 0 (r i) / (a i).w - allowance/(n i:ℝ) ≤
      (a i).tail 0 (r i) / (a i).w := by
  have hB := hw.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [big_length hn hB,he,hp,h0] with i hi he' hp' hi'
  rw [(a i).first_tail hp'.1, add_div,sub_eq_add_neg]
  apply add_le_add le_rfl
  rw [le_div_iff₀ hi',Pattern.tail_eq _ he']
  exact (le_of_eq (by ring)).trans ((a i).coarse hi hp' (le_refl 1))
end EK.Transition
