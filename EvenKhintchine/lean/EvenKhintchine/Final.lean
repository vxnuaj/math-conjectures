import EvenKhintchine.AllWinner
import EvenKhintchine.RootCost
import EvenKhintchine.Optimal
import EvenKhintchine.FixedSum
import EvenKhintchine.SecondOrder

/-! The crossing used at every odd length, and attainment of the
optimal coefficient for the winning family, including a tie. -/

noncomputable section
namespace EK.Transition
open Real Filter Topology Set

theorem lengthE_min (k : ℕ) : 2 ≤ lengthE k := by unfold lengthE; omega

/-- The critical exponent for the length `2*k+3`. -/
def critical (k : ℕ) : ℝ :=
  (Lattice.all_crossing (lengthE_min k) (even_E k)).choose

theorem critical_spec (k : ℕ) :
    Crossing (lengthE k) (critical k) ∧
    2 + 1/64 < critical k ∧ 1/42000 < (3-critical k) * Strip.height (lengthO k) :=
  (Lattice.all_crossing (lengthE_min k) (even_E k)).choose_spec

theorem critical_iff (k : ℕ) {p : ℝ} (hp : p ∈ Ioo (2:ℝ) 3) :
    moment (flat (lengthO k)) p = moment (flat (lengthE k)) p ↔ p = critical k :=
  (critical_spec k).1.unique hp.1 hp.2

theorem critical_classification (k : ℕ) {p : ℝ} (hp : p ∈ Ioo (2:ℝ) 3) :
    Classification (lengthE k) (critical k) p :=
  all_classification (lengthE_min k) (even_E k) (critical_spec k).1 hp.1 hp.2

theorem critical_error :
    ∀ᶠ k in atTop, |(3-critical k)*level k - 2*profile (critical k)| ≤
      2*ratioConst/√(lengthO k) := by
  have h : ∀ᶠ k in atTop, Crossing (2*k+2) (critical k) :=
    Eventually.of_forall fun k => (critical_spec k).1
  filter_upwards [eventually_accurate,(crossing_limits h).2.2] with k ha he
  rw [he,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ha.error (Ioo_subset_Icc_self (critical_spec k).1.inside))
    (by norm_num)

theorem critical_asymptotic :
    Tendsto (fun k => ((3-critical k)*level k - 2*log 2)*level k) atTop
      (𝓝 (-4*log 2*crossSlope)) :=
  second_order (Eventually.of_forall fun k => (critical_spec k).1)

theorem closed_winner (m : ℕ) (q p : ℝ) : IsClosed {c | WinnerBound m q p c} := by
  simp only [WinnerBound, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

/-- The largest coefficient in the one-family inequality of the paper. -/
def bestWinner (k : ℕ) (p : ℝ) :=
  sSup {c | WinnerBound (lengthE k) (critical k) p c}

theorem best_winner_order :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ k, ∀ p ∈ Ioo (2:ℝ) 3,
      IsGreatest {c | WinnerBound (lengthE k) (critical k) p c} (bestWinner k p) ∧
      d * winnerOrder k (critical k) p ≤ bestWinner k p ∧
      bestWinner k p ≤ B * winnerOrder k (critical k) p := by
  obtain ⟨d,B,hd,hB,hs⟩ := all_winner
  refine ⟨d,B,hd,hB,fun k p hp => ?_⟩
  obtain ⟨hl,hu⟩ := hs k _ (critical_spec k).1 p hp
  have h := (closed_winner _ _ _).isGreatest_csSup ⟨_,hl⟩ ⟨_,fun c hc => hu c hc⟩
  exact ⟨h,h.2 hl,hu _ h.1⟩

theorem best_winner_tie (k : ℕ) : bestWinner k (critical k) = 0 := by
  obtain ⟨d,B,hd,hB,hs⟩ := best_winner_order
  have h := (hs k _ (critical_spec k).1.inside).2
  have hr : winnerOrder k (critical k) (critical k) = 0 := by
    refine le_antisymm ?_ (order_range k _ (critical_spec k).1.inside).1
    exact min_le_of_right_le (by simp [phaseDistance])
  rw [hr,mul_zero,mul_zero] at h
  exact le_antisymm h.2 h.1

end EK.Transition

namespace EK.Hilbert
open Transition Set
universe u

theorem critical_odd {k : ℕ} {p : ℝ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : Fin (lengthO k) → H}
    (hp : p ∈ Ioo (2:ℝ) 3) (hv : unit v) :
    momentH v p ≤ Best (lengthE k) p ∧
    (momentH v p = Best (lengthE k) p ↔ OnLine v ∧
      ((critical k ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ critical k ∧ IsPad (lengths v)))) :=
  all_odd (lengthE_min k) (even_E k) (critical_spec k).1 hp.1 hp.2 hv

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem closed_vector_winner (m : ℕ) (q p : ℝ) : IsClosed {c | VectorWinner H m q p c} := by
  simp only [VectorWinner, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

def bestWinner (k : ℕ) (p : ℝ) :=
  sSup {c | VectorWinner H (lengthE k) (critical k) p c}

theorem best_winner_order :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ k,
      ∀ (G : Type u) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Nontrivial G],
      ∀ p ∈ Ioo (2:ℝ) 3,
      IsGreatest {c | VectorWinner G (lengthE k) (critical k) p c} (bestWinner G k p) ∧
      d * winnerOrder k (critical k) p ≤ bestWinner G k p ∧
      bestWinner G k p ≤ B * winnerOrder k (critical k) p := by
  obtain ⟨d,B,hd,hB,hs⟩ := all_odd_winner.{u}
  refine ⟨d,B,hd,hB,?_⟩
  intro k G _ _ _ p hp
  obtain ⟨hl,hu⟩ := hs k _ (critical_spec k).1 G p hp
  have h := (closed_vector_winner _ _ _ _).isGreatest_csSup ⟨_,hl⟩ ⟨_,fun c hc => hu c hc⟩
  exact ⟨h,h.2 hl,hu _ h.1⟩

end EK.Hilbert

namespace EK.SqrtChord
open Transition Real Finset

/-- The low-sum comparison, both equality statements and the full fourth-moment
term at the logarithmic endpoint, with no assumption on the support. -/
theorem low_complete {m : ℕ} {a : Fin (m+1) → ℝ} {p : ℝ}
    (hm : 6 ≤ m) (he : Even m) (ha : ∑ i, a i^2 = 1)
    (hs : ∑ i, |a i| ≤ √(m:ℝ)) (hp : 2 < p) (hu : p < 3) :
    moment a p + (p-2)/10000*(fourth a-1/m) ≤ moment (flat m) p ∧
    (moment a p = moment (flat m) p ↔ IsPad a) ∧
    entropy a + (fourth a-1/m)/10000 ≤ entropy (flat m) ∧
    (entropy a = entropy (flat m) ↔ IsPad a) := by
  have h0 : 0 < m := by omega
  have hz (h : padCost a ≤ 0) : IsPad a := by
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => Transition.cost a (pad j))
    rw [padCost,hj] at h
    exact ⟨j,cost_zero (le_antisymm h (Transition.cost_nonneg ..))⟩
  refine ⟨low_fourth hm he ha hs hp hu,⟨?_,fun h => padded_eq h p⟩,?_,⟨?_,?_⟩⟩
  · intro h
    apply hz
    have hb := low hm he ha hs hp hu
    rw [h,add_le_iff_nonpos_right] at hb
    exact nonpos_of_mul_nonpos_right hb (by linarith : 0 < (p-2)/70000)
  · let j : Fin (m+1) := 0
    have heq : moment (pad j) = moment (flat m) := funext (pad_value j)
    have hd := deriv_moment (pad j)
    rw [heq] at hd
    rw [← hd.unique (deriv_moment (flat m))]
    apply endpoint (ha.trans (pad_unit h0 j).symm)
    intro r hr hr'
    rw [heq]
    linarith only [low_fourth hm he ha hs hr hr']
  · intro h
    apply hz
    linarith only [low_log hm he ha hs,h]
  · intro h
    have hd := deriv_moment a
    rw [show moment a = moment (flat m) from funext (padded_eq h)] at hd
    exact hd.unique (deriv_moment _)

end EK.SqrtChord

namespace EK
open Real

theorem one_sign {a : Fin 1 → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    IsFlat a ∧ (∀ p, moment a p = 1) ∧ entropy a = 0 := by
  have h : |a 0| = 1 := by
    simpa only [Fin.sum_univ_one,sqrt_sq_eq_abs,sqrt_one] using congrArg Real.sqrt ha
  have hv (s : Fin 1 → Bool) : |value a s| = 1 := by
    simp only [value,Fin.sum_univ_one,abs_mul,h,one_mul,sign]
    split <;> norm_num
  refine ⟨fun i => ?_,?_,?_⟩
  · fin_cases i
    simpa using h
  · intro p
    change Cube.avg (fun s => |value a s|^p) = 1
    simp only [hv,one_rpow,Cube.avg_const]
  · simp [entropy,hv]

namespace Hilbert

theorem one_sign {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin 1 → H} (hv : unit v) :
    OnLine v ∧ IsFlat (lengths v) ∧ (∀ p, momentH v p = 1) ∧ entropyH v = 0 := by
  have h : ‖v 0‖ = 1 := by
    simpa [unit,Fin.sum_univ_one] using congrArg Real.sqrt hv
  have hs (s : Fin 1 → Bool) : ‖sample v s‖ = 1 := by
    simp only [sample,Fin.sum_univ_one,norm_smul,Real.norm_eq_abs,h,sign,mul_one]
    split <;> norm_num
  refine ⟨⟨v 0,fun _ => 1,h,fun i => ?_⟩,fun i => ?_,?_,?_⟩
  · fin_cases i; simp
  · fin_cases i; simpa [lengths] using h
  · intro p; simp only [momentH,hs,one_rpow,Cube.avg_const]
  · simp [entropyH,hs,Cube.avg_const]

end Hilbert
end EK

namespace EK.Hilbert
open Real Set
universe u

def evenCoefficients : Set ℝ :=
  {c | ∀ n : ℕ, 6 ≤ n → Even n → ∀ p, 2 < p → p < 3 → ScalarBound n p c}
def evenLogCoefficients : Set ℝ :=
  {c | ∀ n : ℕ, 6 ≤ n → Even n → ScalarLog n c}

theorem closed_even : IsClosed evenCoefficients := by
  simp only [evenCoefficients, ScalarBound, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by fun_prop) continuous_const

theorem closed_even_log : IsClosed evenLogCoefficients := by
  simp only [evenLogCoefficients, ScalarLog, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by fun_prop) continuous_const

theorem even_optima :
    ∃ C L : ℝ, 1/10000 ≤ C ∧ C ≤ L ∧ L ≤ 3*log (256/243)/16 ∧
      IsGreatest evenCoefficients C ∧ IsGreatest evenLogCoefficients L ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H],
        IsGreatest {c | ∀ n : ℕ, 6 ≤ n → Even n → ∀ p, 2 < p → p < 3 →
          VectorBound H n p c} C ∧
        IsGreatest {c | ∀ n : ℕ, 6 ≤ n → Even n → VectorLog H n c} L := by
  have hs : (1/10000:ℝ) ∈ evenCoefficients := by
    intro n hn he p hp hu a ha
    convert EK.stability hn he hp hu a ha using 2
    ring
  have hi : evenCoefficients ⊆ evenLogCoefficients :=
    fun _ h n hn he => scalar_to_log (by omega) (h n hn he)
  have hu : 3*log (256/243)/16 ∈ upperBounds evenLogCoefficients :=
    fun _ h => (six_cap (h 6 le_rfl (by decide))).1
  have hc := closed_even.isGreatest_csSup ⟨_,hs⟩ ⟨_,fun _ h => hu (hi h)⟩
  have hl := closed_even_log.isGreatest_csSup ⟨_,hi hs⟩ ⟨_,hu⟩
  refine ⟨_,_,hc.2 hs,hl.2 (hi hc.1),hu hl.1,hc,hl,?_⟩
  intro H _ _ _
  exact ⟨⟨(optimal_transfer H _).mp hc.1,fun _ h => hc.2 ((optimal_transfer H _).mpr h)⟩,
    ⟨(optimal_log_transfer H _).mp hl.1,fun _ h => hl.2 ((optimal_log_transfer H _).mpr h)⟩⟩

end EK.Hilbert

namespace EK.Layer
open Real Set Finset Lattice

/-- The parameter is determined by the sum of absolute coordinates, even
at the flat endpoint where the derivative of the sum vanishes. -/
theorem scale_injective {m : ℕ} (hm : 0 < m) :
    InjOn (fun u => ((m:ℝ)+1-u)/scale m u) (Icc (0:ℝ) 1) := by
  intro u hu v hv he
  change ((m:ℝ)+1-u)/scale m u = ((m:ℝ)+1-v)/scale m v at he
  have h := congrArg (fun x : ℝ => x^2)
    ((div_eq_div_iff (scale_pos hm u).ne' (scale_pos hm v).ne').mp he)
  simp only [mul_pow,scale_sq] at h
  have hf : (m:ℝ)*(v-u)*(m*(u+v)+u*(1-v)+v*(1-u)) = 0 := by
    linear_combination h
  rcases (add_nonneg hu.1 hv.1).eq_or_lt with hz|hp
  · linarith only [hu.1,hv.1,hz]
  have hpos : 0 < (m:ℝ)*(u+v)+u*(1-v)+v*(1-u) :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hu.1 (sub_nonneg.mpr hv.2)))
      (mul_nonneg hv.1 (sub_nonneg.mpr hu.2))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hpos.ne')).resolve_left
    (by positivity))).symm

/-- For a prescribed real sum, one arc point realizes both maxima and its
orbit gives all equality cases simultaneously for every exponent. -/
theorem prescribed_sum {m : ℕ} (hm : 2 ≤ m) (he : Even m) {s : ℝ}
    (hs : s ∈ Icc √(m:ℝ) (√((m:ℝ)+1))) :
    ∃! u : ℝ, u ∈ Icc (0:ℝ) 1 ∧ ((m:ℝ)+1-u)/scale m u = s ∧
      (∑ i, oneSmall m (1-u) i ^ 2) = 1 ∧ (∑ i, |oneSmall m (1-u) i|) = s ∧
      ∀ a : Fin (m+1) → ℝ, (∑ i, a i^2) = 1 → (∑ i, |a i|) = s →
        (entropy a ≤ entropy (oneSmall m (1-u)) ∧
          (entropy a = entropy (oneSmall m (1-u)) ↔ OnArc u a)) ∧
        ∀ p ∈ Ioo (2:ℝ) 3, moment a p ≤ moment (oneSmall m (1-u)) p ∧
          (moment a p = moment (oneSmall m (1-u)) p ↔ OnArc u a) := by
  have hm0 : 0 < m := by omega
  let f := fun x : ℝ => ((m:ℝ)+1-x)/scale m x
  have hc : Continuous f := by
    apply Continuous.div (by fun_prop)
    · unfold scale;fun_prop
    · exact fun x => (scale_pos hm0 x).ne'
  have h1 : f 1 = √(m:ℝ) := by
    simp only [f,scale,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      add_sub_cancel_right]
    rw [div_eq_iff (by positivity),mul_self_sqrt (by positivity)]
  have h0 : f 0 = √((m:ℝ)+1) := by
    simp only [f,scale,sub_zero,one_pow]
    rw [div_eq_iff (by positivity),mul_self_sqrt (by positivity)]
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show s ∈ Icc (f 1) (f 0) by rwa [h1,h0])
  refine ⟨u,⟨hu,h,oneSmall_unit hm0 _,?_,?_⟩,?_⟩
  · rw [← point_vec]
    have hn (i : Fin (m+1)) : 0 ≤ vec u (point m) i :=
      div_nonneg ((point_frame m).row_range hu i).1 (scale_pos hm0 u).le
    simp only [abs_of_nonneg (hn _)]
    simp only [vec,← sum_div,(point_frame m).row_sum]
    exact h
  · intro a ha hsum
    have ht : (∑ i, |a i|) = ((m:ℝ)+1-u)/scale m u := hsum.trans h.symm
    exact ⟨fixed_sum_log hm he ha hu ht,fun _ hp => fixed_sum hm he ha hu ht hp.1 hp.2⟩
  · intro v hv
    exact scale_injective hm0 hv.1 hu (hv.2.1.trans h.symm)

end EK.Layer

namespace EK.Hilbert
open Real Cube Pair Transition

theorem best_two_scalar {p : ℝ} (hp : 2 < p) (hu : p < 4) (c : ℝ) :
    ScalarBound 2 p c ↔ (p-2)*c ≤ 2*gain (p/2-1) := by
  constructor
  · intro h
    have hh := h (axis 1) (axis_unit 1)
    rw [axis_moment,axis_exact.1,value_flat hp] at hh
    unfold gain;linarith only [hh]
  exact fun h => restrict_scalar ((best_two ℝ hp hu c).mpr h)

theorem best_two_log_scalar (c : ℝ) : ScalarLog 2 c ↔ c ≤ log 2 := by
  constructor
  · intro h
    have hh := h (axis 1) (axis_unit 1)
    rw [axis_exact.1,axis_exact.2,log_flat] at hh
    linarith only [hh]
  exact fun h => restrict_log ((best_two_log ℝ c).mpr h)

theorem short_even {n : ℕ} (hn : n = 2 ∨ n = 4) {p : ℝ} (hp : 2 < p) (hu : p < 4)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : Fin n → H} (hv : unit v) :
    momentH v p ≤ moment (flat n) p ∧
    (momentH v p = moment (flat n) p ↔ OnLine v ∧ IsFlat (lengths v)) := by
  refine lift_max (by omega) hp (P:=IsFlat) ?_ (fun _ => support_flat (by omega)) hv
  rcases hn with rfl|rfl
  · exact sharp_two p hp
  · exact sharp_four p hp hu

end EK.Hilbert
