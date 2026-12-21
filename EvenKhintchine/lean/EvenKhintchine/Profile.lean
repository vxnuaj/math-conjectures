import EvenKhintchine.Moderate

noncomputable section
namespace EK.Transition
open Real Filter Topology Set
variable {m k : ℕ} {p B : ℝ}

theorem phase_odd (h : Odd m) (k : ℕ) : phase m k = (-1:ℝ)^(k+1) := by
  rw [phase,← pow_mul,mul_comm,pow_mul,h.neg_one_pow]

theorem phase_even (h : Even m) (k : ℕ) : phase m k = 1 := by
  rw [phase,← pow_mul,mul_comm,pow_mul,h.neg_one_pow,one_pow]

def peakTerm (d : Fin m → ℝ) (p : ℝ) (k : ℕ) := Minor.wt p (center k) * peak d (k+1)
def moving (d : Fin m → ℝ) (p : ℝ) := ∑' k, peakTerm d p k

theorem peakSum (d : Fin m → ℝ) (hp : p ∈ Icc (2:ℝ) 3) :
    HasSum (peakTerm d p) (moving d p) ∧ waveCost d/48 ≤ moving d p ∧
      moving d p ≤ waveCost d/48+(3-p)/3 := by
  obtain ⟨S,h,h1,h2⟩ := moving_series d hp
  have hh := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_mul,
    zero_rpow (by linarith [hp.1] : p+1 ≠ 0),div_zero,sub_zero] at hh
  have hs : HasSum (peakTerm d p) S := by
    apply hh.congr_fun
    intro k
    rw [peakTerm,Minor.wt,show -1-p=-(p+1) by ring,rpow_neg (by unfold center;positivity),
      center,div_eq_mul_inv,mul_comm]
  rw [moving,hs.tsum_eq]
  exact ⟨hs,h1,h2⟩

theorem peakTerm_bound (d : Fin m → ℝ) (hp : 2 ≤ p) (k : ℕ) :
    |peakTerm d p k| ≤ 2 * seriesDom k := by
  have h : (k:ℝ)+1 ≤ center k := by
    unfold center;push_cast;nlinarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) k]
  have hw := wt_range hp (center_ge k)
  have hr := peak_range d (k+1)
  rw [peakTerm,abs_of_nonneg (mul_nonneg hw.1 hr.1),mul_comm]
  exact mul_le_mul hr.2 ((wt_dom hp (center_ge k)).trans (dom_le h)) hw.1 (by norm_num)

namespace Pattern
variable (a : Pattern m)

theorem cf_off (he : a.e = 0) (u : ℝ) : cf a.off u = cf a.d u := by
  simp [cf,off,Fin.prod_univ_succ,he]

theorem bill_error (hm : 4 ≤ m) (ho : Odd m) (he : a.e = 0)
    (hp : p ∈ Icc (2:ℝ) 3) (hB : a.w ≤ B) (k : ℕ) :
    |a.bill k p - J m * peakTerm a.d p k| ≤
      ((8+9*errK k B*B)/√m)*drift := by
  have hh := a.piece_error hm hp hB k
  have ht := jumpCell_error (by omega : 0 < m) hp k
  have heq : peakTerm a.d p k = Minor.wt p (center k)*(1-phase m k) +
      Minor.wt p (center k)*a.amp k := by
    rw [peakTerm,peak,amp,phase_odd ho,cf_off _ he,center]
    ring
  rw [bill,heq,mul_add,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ht hh).trans ?_)
  rw [← add_mul,← add_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB
      (mul_nonneg (by norm_num) (errK_nn _ _)))) (sqrt_nonneg _)) drift_nn
end Pattern

variable {ι : Type*} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ} {a : ∀ i, Pattern (n i)}

theorem big_length (hn : Tendsto n L atTop) (hB : ∀ᶠ i in L, (a i).w ≤ B) :
    ∀ᶠ i in L, 512*(a i).w+8 ≤ (n i:ℝ) := by
  filter_upwards [hB,(tendsto_natCast_atTop_atTop.comp hn).eventually
    (eventually_ge_atTop (512*B+8))] with i hi hu
  change 512*B+8 ≤ (n i:ℝ) at hu
  linarith

theorem profile_limit (hn : Tendsto n L atTop) (ho : ∀ᶠ i in L, Odd (n i))
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) (he : ∀ᶠ i in L, (a i).e = 0)
    (hB : ∀ᶠ i in L, (a i).w ≤ B) :
    Tendsto (fun i => (a i).excess 0 (r i) - area * moving (a i).d (r i)) L (𝓝 0) := by
  let f i k := (a i).bill k (r i) - area*peakTerm (a i).d (r i) k
  have h1 (k) : Tendsto (fun i => f i k) L (𝓝 0) := by
    have hh : Tendsto (fun i => (a i).bill k (r i) - J (n i)*peakTerm (a i).d (r i) k)
        L (𝓝 0) := by
      refine negligible ?_ (show Tendsto (fun i => ((8+9*errK k B*B)/√(n i))*drift) L (𝓝 0)
        by simpa using ((scale_top hn).const_div_atTop (8+9*errK k B*B)).mul_const drift)
      filter_upwards [hn.eventually (eventually_ge_atTop 4),ho,hp,he,hB] with i hi hi' hr h0 hb
      exact (a i).bill_error hi hi' h0 hr hb k
    have ht := negligible_mul (f:=fun i => J (n i)-area)
      (g:=fun i => peakTerm (a i).d (r i) k)
      (by simpa using (J_limit.comp hn).sub_const area)
      (hp.mono fun i hi => peakTerm_bound (a i).d hi.1 k)
    convert! hh.add ht using 2
    · unfold f;ring
    · simp
  have h2 : ∀ᶠ i in L, ∀ k, ‖f i k‖ ≤ (384+2*area) * seriesDom k := by
    filter_upwards [big_length hn hB,hp] with i hi hr k
    rw [norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos area_pos]
    linarith only [(a i).bill_le hi hr.1 k,
      mul_le_mul_of_nonneg_left (peakTerm_bound (a i).d hr.1 k) area_pos.le]
  have h := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => (0:ℝ))
    (dom_sum.mul_left (384+2*area)) h1 h2
  rw [tsum_zero] at h
  apply h.congr'
  filter_upwards [hp] with i hi
  exact (((a i).bill_sum hi.1).sub ((peakSum (a i).d hi).1.mul_left area)).tsum_eq
end EK.Transition
