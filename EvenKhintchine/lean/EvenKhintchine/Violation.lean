import EvenKhintchine.Resize

noncomputable section
namespace EK.Transition
open Real Set
variable {m n : ℕ} {p c : ℝ}

/-- Failure of the two-branch estimate at a normalized vector. -/
structure Beats (x : Config m) (c p : ℝ) : Prop where
  pos : 0 < c
  range : p ∈ Ioo (2:ℝ) 3
  diag : moment (flat (m+1)) p - (p-2)*(c*cost x.v (flat (m+1))) < moment x.v p
  pad : moment (flat m) p - (p-2)*(c*padCost x.v) < moment x.v p

def Pattern.raw (a : Pattern m) (p : ℝ) := a.H p + rate m p * a.tail 0 p

theorem Pattern.raw_score (a : Pattern m) (hp : 2 ≤ p) :
    a.raw p = a.score p - rate m p * jumpRay m p := by
  rw [Pattern.raw,Pattern.score,a.tail_abs hp];ring

theorem drop_two (hm : 0 < m) (he : Even m) (hp : p ∈ Ioo (2:ℝ) 3) :
    (dropped m 2).score p =
    (↑(m+2:ℕ):ℝ)^2 * constant p * (moment (flat (m+2)) p - moment (flat m) p) := by
  have hh := (dropped m 2).signed_score (by omega) (dropped_model hm _) hp.1 hp.2
  rw [Pattern.tail_eq _ (he.add (by decide))] at hh
  exact hh

namespace Beats
variable {x : Config m}

theorem closed (h : Beats x c p) : p ∈ Icc (2:ℝ) 3 := ⟨h.range.1.le,h.range.2.le⟩

theorem full_pos (h : Beats x c p) : 0 < x.full.w := by
  refine lt_of_le_of_ne x.full.w_nn (fun he => ?_)
  have heq := x.full.w_eq x.full_model he.symm (by omega) h.range.1 h.range.2
  have hf := x.F_near (by linarith)
  have h0 : x.F = 0 := by linarith only [hf,he,x.F_nn]
  have hh := (mul_eq_zero.mp h0).resolve_left (by positivity)
  have ht := h.diag
  rw [hh,heq,mul_zero,mul_zero,sub_zero] at ht
  exact lt_irrefl _ ht

theorem near_pos (h : Beats x c p) (hm : 0 < m) (j : Fin (m+1)) :
    0 < (x.near j).w := by
  refine lt_of_le_of_ne (x.near j).w_nn (fun he => ?_)
  have heq := (x.near j).w_eq (x.near_model j) he.symm hm h.range.1 h.range.2
  have hf := x.G_near hm j (by linarith)
  have h0 : x.G = 0 := by linarith only [hf,he,x.G_nn]
  have hh := (mul_eq_zero.mp h0).resolve_left (by positivity)
  have ht := h.pad
  rw [hh,heq,mul_zero,mul_zero,sub_zero] at ht
  exact lt_irrefl _ ht

private theorem weighted (h : Beats x c p) {a b N : ℝ} (hN : 0 < N)
    (hb : 0 ≤ N*b) (ha : a - (p-2)*(c*b) < moment x.v p) :
    N * constant p * (a - moment x.v p) < c*(N*b) := by
  have hc := constant_pos h.range.1 h.range.2
  have ht := mul_lt_mul_of_pos_left (show a - moment x.v p < (p-2)*(c*b) by linarith)
    (mul_pos hN hc)
  have hu := mul_le_mul_of_nonneg_right
    (show (p-2)*constant p ≤ 1 by linarith [(normalized_range h.range.1 h.range.2).2])
    (mul_nonneg h.pos.le hb)
  linarith only [ht,hu]

theorem raw_full (h : Beats x c p) : x.full.raw p < c*x.F := by
  rw [Pattern.raw,x.full.signed_score (by omega) x.full_model h.range.1 h.range.2]
  exact h.weighted (by positivity) x.F_nn h.diag

theorem score_full (h : Beats x c p) :
    x.full.score p < rate (m+1) p * jumpRay (m+1) p + c*x.F := by
  have hh := h.raw_full
  rw [Pattern.raw_score _ h.range.1.le] at hh
  linarith only [hh]

theorem padded (h : Beats x c p) :
    (↑(m+1:ℕ):ℝ)^2 * constant p * (moment (flat m) p - moment x.v p) < c*x.G :=
  h.weighted (by positivity) x.G_nn h.pad

theorem score_pad (h : Beats x c p) (hm : 0 < m) :
    x.full.score p < (dropped m 1).score p + c*x.G := by
  have h1 := x.full.signed_score (by omega) x.full_model h.range.1 h.range.2
  have h2 := (dropped m 1).signed_score (by omega) (dropped_model hm 1) h.range.1 h.range.2
  change x.full.raw p = _ at h1
  change (dropped m 1).raw p = _ at h2
  rw [Pattern.raw_score _ h.range.1.le] at h1 h2
  linarith only [h.padded,h1,h2]

theorem raw_near (h : Beats x c p) (hm : 0 < m) (j : Fin (m+1)) :
    (x.near j).raw p < c*x.G := by
  rw [Pattern.raw,(x.near j).signed_score hm (x.near_model j) h.range.1 h.range.2]
  have hh := h.padded
  have hc := mul_nonneg h.pos.le x.G_nn
  rcases le_total (moment (flat m) p) (moment x.v p) with hl|hl
  · by_cases hz : moment (flat m) p = moment x.v p
    · rw [hz,sub_self,mul_zero] at hh ⊢;exact hh
    exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (mul_pos (by positivity)
      (constant_pos h.range.1 h.range.2)) (sub_neg.mpr (lt_of_le_of_ne hl hz))) hc
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by gcongr;omega) (constant_pos h.range.1 h.range.2).le)
    (sub_nonneg.mpr hl)) hh

theorem control (h : Beats x c p) (hm : 4 ≤ m) (he : Even m) :
    x.full.C/160000 ≤ (dropped m 2).score p + 4*c*x.G := by
  have h0 : 0 < m := by omega
  have hi := constant_pos h.range.1 h.range.2
  have hs := stability (show 6 ≤ m+2 by omega) (he.add (by decide)) h.range.1 h.range.2
    (Fin.cons (0:ℝ) x.v) (by simpa [Fin.sum_univ_succ] using x.unit)
  rw [moment_zero_cons] at hs
  let N := (↑(m+2:ℕ):ℝ)
  let M := (↑(m+1:ℕ):ℝ)
  have hM : M^2 ≤ N^2 := by unfold M N;gcongr;omega
  have hN : N^2 ≤ 4*M^2 := by unfold M N;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hD : x.full.C ≤ N^2 * defect (Fin.cons (0:ℝ) x.v) := by
    rw [Config.full_C,offset_quartic]
    exact mul_le_mul hM (padded_defect (by omega) x.v x.unit) (by unfold defect;positivity)
      (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg N) hi.le)
  have h2 := mul_le_mul_of_nonneg_right (normalized_range h.range.1 h.range.2).1
    (show 0 ≤ N^2 * defect (Fin.cons (0:ℝ) x.v) by unfold defect;positivity)
  have h3 : N^2 * constant p * (moment (flat m) p - moment x.v p) ≤ 4*c*x.G := by
    rcases le_total (moment (flat m) p) (moment x.v p) with hl|hl
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hi.le)
        (sub_nonpos.mpr hl)).trans (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) x.G_nn)
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hi.le) (sub_nonneg.mpr hl)
    have hh : M^2 * constant p * (moment (flat m) p - moment x.v p) < c*x.G := h.padded
    linarith only [ht,hh]
  rw [drop_two h0 he h.range]
  unfold N at *
  linarith only [hD,h1,h2,h3]
end Beats
end EK.Transition
