module
public import PlanarCover.MinorPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! An explicit finite, all-start cover lower bound from distance comparison. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real Voltage
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {D k : ℕ} {F r : ℝ}

def packGain (L : ℝ) : ℝ := L - 4 * log (1+L) - 8

lemma bin_gain {L p : ℝ} (a : 0 ≤ L) (b : exp (3*L/4) ≤ p) :
    packGain L ≤ 2 * (1 - 1/(1+L)) *
      (log p - log (2*(exp (L/4)*(1+L)^2+1)) - 1) := by
  have e : 0 < p := (exp_pos _).trans_le b
  have w : 1 ≤ 1+L := by linarith
  have l : 0 < 1+L := by linarith
  have h := (le_log_iff_exp_le e).mpr b
  have q : 1 ≤ exp (L/4)*(1+L)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by linarith)) (one_le_pow₀ w)
  have y := log_le_log (by positivity : 0 < 2*(exp (L/4)*(1+L)^2+1))
    (by linarith : 2*(exp (L/4)*(1+L)^2+1) ≤ 2*(2*(exp (L/4)*(1+L)^2)))
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2*(exp (L/4)*(1+L)^2) ≠ 0),
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : exp (L/4)*(1+L)^2 ≠ 0),
    log_mul (exp_pos _).ne' (pow_pos l _).ne',log_exp,log_pow] at y
  push_cast at y
  have low : packGain L + 2 ≤ 2*(log p - log (2*(exp (L/4)*(1+L)^2+1)) - 1) := by
    unfold packGain
    linarith only [h,y,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have pos : 0 ≤ 1-1/(1+L) := sub_nonneg.mpr ((div_le_one l).mpr w)
  have u : packGain L ≤ (1-1/(1+L))*(packGain L+2) := by
    field_simp
    unfold packGain
    linarith only [a,log_nonneg w]
  linarith only [u,mul_le_mul_of_nonneg_left low pos]

/-- Any packing with at least n^(3/4) points and separation 2r suffices. -/
theorem packing_time (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V)
    {P : Finset V} (size : exp (3 * log (Fintype.card V)/4) ≤ (P.card:ℝ)) (p : 0 < r)
    (sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → 2*r ≤ resistance G u v) :
    ((Fintype.card V:ℝ)-1)*r*packGain (log (Fintype.card V)) ≤ expected G x := by
  let L := log (Fintype.card V)
  let N := (Fintype.card V:ℝ)
  have a : 0 ≤ L := log_natCast_nonneg _
  have y : 1 < N := by unfold N; exact_mod_cast n
  have z : 0 < N := by linarith
  have w : 1 ≤ 1+L := by linarith
  have l : 0 < 1+L := by linarith
  have u : 0 ≤ expected G x := (H_nn sc x x).trans (H_le sc n x x)
  change (N-1)*r*packGain L ≤ _
  rcases le_total (packGain L) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr y.le) p.le) h).trans u
  rcases le_total (N*r*(1+L)) (expected G x) with done|fast
  · refine le_trans ?_ done
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) p.le)
      (by unfold packGain; linarith only [log_nonneg w]) h (by positivity)
  let t := r/(1+L)
  let B := exp (L/4)*(1+L)^2
  have ht : 0 < t := div_pos p l
  have tr : t ≤ r := div_le_self p.le w
  have b : 0 ≤ B := by unfold B; positivity
  have ne : P.Nonempty := card_pos.mp (by exact_mod_cast (exp_pos _).trans_le size)
  have bound : expected G x ≤ (P.card:ℝ) * t * B := calc
    _ ≤ N*r*(1+L) := fast
    _ = exp (3*L/4)*t*B := by
      have e : exp (3*L/4)*exp (L/4) = N := by
        rw [← exp_add,show 3*L/4 + L/4 = L by ring]
        exact exp_log z
      unfold t B
      field_simp
      rw [← e]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size ht.le) b
  refine le_trans ?_ (separation sc n x ne ht tr b sep bound)
  have m := vol_min sc x
  change 2*(N-1) ≤ vol G at m
  have ratio : 2*(r-t)*(log P.card - log (2*(B+1)) - 1) ≥ r*packGain L := by
    have g := mul_le_mul_of_nonneg_left (bin_gain a size) p.le
    have e : r-t = r*(1-1/(1+L)) := by unfold t; ring
    rw [e]
    unfold B
    linarith only [g]
  have s := mul_le_mul_of_nonneg_right m (mul_nonneg p.le h)
  linarith only [s,mul_le_mul_of_nonneg_left ratio (vol_pos sc n).le]

theorem metric_time (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (cap : ∀ x, (G x).card ≤ D) (pos : 0 < F) (cmp : Compared G F) (x : V) :
    ((Fintype.card V:ℝ)-1) * log (Fintype.card V) * packGain (log (Fintype.card V)) /
      (8*F*log ((D:ℝ)+2)) ≤ expected G x := by
  obtain ⟨P,sz,sep⟩ := distance_packing sc n cap pos cmp
  have y : 1 < (Fintype.card V:ℝ) := by exact_mod_cast n
  have z := log_pos y
  have w := cap_log D
  refine le_trans (le_of_eq ?_) (packing_time sc n x sz (by positivity) sep)
  ring

theorem minor_time (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (cap : ∀ x, (G x).card ≤ D) (hk : 0 < k) (ex : Excludes G (k+1)) (x : V) :
    ((Fintype.card V:ℝ)-1) * log (Fintype.card V) * packGain (log (Fintype.card V)) /
      (8*optimum k*log ((D:ℝ)+2)) ≤ expected G x := by
  have p : 0 < optimum k := by linarith only [lower_optimum hk]
  exact metric_time sc n cap p (((valid_iff hk).mpr le_rfl) G sc ex) x


lemma packGain_large {L : ℝ} (h : 96 ≤ L) : L/2 ≤ packGain L := by
  have l : 0 < 1+L := by linarith
  have t := log_le_sub_one_of_pos (show 0 < (1+L)/16 by positivity)
  have e : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,log_pow]
    norm_num
  rw [log_div l.ne' (by norm_num),e] at t
  unfold packGain
  linarith only [h,t,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The threshold and the coefficient are independent of the minor and the cap. -/
theorem minor_lower (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (cap : ∀ x, (G x).card ≤ D) (hk : 0 < k) (ex : Excludes G (k+1)) (x : V)
    (large : 96 ≤ log (Fintype.card V)) :
    Summable (tailProb G x) ∧
    (Fintype.card V:ℝ) * (log (Fintype.card V))^2 /
      (32*optimum k*log ((D:ℝ)+2)) ≤ expected G x := by
  refine ⟨sums sc n _ _,le_trans ?_ (minor_time sc n cap hk ex x)⟩
  have p : 0 < optimum k := by linarith only [lower_optimum hk]
  have w := cap_log D
  have b : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 2 ≤ Fintype.card V from n)
  have l := log_natCast_nonneg (Fintype.card V)
  have a := mul_le_mul (by linarith only [b] : (Fintype.card V:ℝ)/2 ≤ Fintype.card V - 1)
    (packGain_large large) (by positivity) (by linarith only [b])
  field_simp
  linarith only [a]

end Cover.Law
end
