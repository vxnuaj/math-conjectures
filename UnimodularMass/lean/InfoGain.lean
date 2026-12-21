import InfoBasic
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β ι : Type} [DecidableEq β] {B : Finset α} {p q : α → ℝ}
    {T : Finset ι} {w : ι → ℝ} {v : ι → α → ℝ}

def divg (B : Finset α) (p q : α → ℝ) := ∑ x ∈ B, p x * (log (p x) - log (q x))

theorem logSum (B : Finset α) (p q : α → ℝ) (np : ∀ x ∈ B, 0 ≤ p x)
    (nq : ∀ x ∈ B, 0 ≤ q x) (ac : ∀ x ∈ B, 0 < p x → 0 < q x) :
    (∑ x ∈ B, p x) * (log (∑ x ∈ B, p x) - log (∑ x ∈ B, q x)) ≤ divg B p q := by
  let a := ∑ x ∈ B, p x
  let b := ∑ x ∈ B, q x
  by_cases e : ∀ x ∈ B, p x = 0
  · rw [sum_eq_zero e,zero_mul,divg,sum_eq_zero (fun x hx => by rw [e _ hx,zero_mul])]
  push Not at e
  obtain ⟨y,hy,ne⟩ := e
  have py := (np y hy).lt_of_ne ne.symm
  have ap : 0 < a := sum_pos' np ⟨y,hy,py⟩
  have bp : 0 < b := sum_pos' nq ⟨y,hy,ac y hy py⟩
  have pt (x) (hx : x ∈ B) : p x * (log a - log b) + p x - (a/b) * q x ≤
      p x * (log (p x) - log (q x)) := by
    rcases (np x hx).eq_or_lt with z|px
    · rw [← z,zero_mul,zero_add,zero_sub,zero_mul]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (nq _ hx))
    have qx := ac x hx px
    have h := log_le_sub_one_of_pos (div_pos (mul_pos (div_pos ap bp) qx) px)
    rw [log_div (by positivity) px.ne',log_mul (by positivity) qx.ne',log_div ap.ne' bp.ne'] at h
    have t := mul_le_mul_of_nonneg_right h px.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ px.ne',one_mul] at t
    linarith
  have h := sum_le_sum pt
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,show ∑ x ∈ B, q x = b from rfl,
    div_mul_cancel₀ _ bp.ne',show ∑ x ∈ B, p x = a from rfl,add_sub_cancel_right] at h
  exact h

theorem process (hp : OnSet B p) (hq : OnSet B q) (ac : ∀ x ∈ B, 0 < p x → 0 < q x)
    (f : α → β) : divg (B.image f) (push B p f) (push B q f) ≤ divg B p q := by
  rw [divg,divg,← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
    (fun x hx => mem_image_of_mem _ hx) (fun x => p x * (log (p x)-log (q x)))]
  exact sum_le_sum fun y _ => logSum (B.filter (fun x => f x = y)) p q
    (fun x _ => hp.nn _) (fun x _ => hq.nn _) (fun x hx => ac _ (mem_filter.mp hx).1)

theorem divgMix (B : Finset α) (T : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) :
    ∑ t ∈ T, w t * divg B (v t) (mix T w v) =
      Hfin B (mix T w v) - ∑ t ∈ T, w t * Hfin B (v t) := by
  have e : ∑ t ∈ T, w t * (∑ x ∈ B, v t x * log (mix T w v x)) =
      ∑ x ∈ B, mix T w v x * log (mix T w v x) := by
    simp only [mix,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [divg,Hfin,mul_sub,sum_sub_distrib,neg_mul,sum_neg_distrib,mul_neg,e]
  ring

theorem gain (hw : OnSet T w) (hv : ∀ i ∈ T, OnSet B (v i)) (f : α → β) :
    H B (mix T w v) f - ∑ t ∈ T, w t * H B (v t) f ≤
      Hfin B (mix T w v) - ∑ t ∈ T, w t * Hfin B (v t) := by
  unfold H
  rw [mix_push,← divgMix,← divgMix]
  apply sum_le_sum
  intro i hi
  rw [← mix_push]
  rcases (hw.nn i).eq_or_lt with z|pos
  · simp [← z]
  exact mul_le_mul_of_nonneg_left (process (hv _ hi) (mixLaw hw hv)
    (fun _ _ => mixPos hw hv hi pos) f) pos.le

theorem cardBound (hp : OnSet B p) (U : Finset α) (sub : ∀ x ∈ B, p x ≠ 0 → x ∈ U) :
    Hfin B p ≤ log (U.card:ℝ) := by
  have off (x) (hx : x ∉ U) : p x = 0 := by
    by_contra nz
    exact hx (sub _ (Classical.byContradiction fun e => nz (hp.off x e)) nz)
  have norm : ∑ i ∈ U, p i = 1 :=
    (show (∑' i, p i) = ∑ i ∈ U, p i from tsum_eq_sum off).symm.trans
      ((tsum_eq_sum hp.off).trans hp.norm)
  have h := logSum U p (fun _ => 1) (fun x _ => hp.nn x)
    (by intros; norm_num) (by intros; norm_num)
  rw [entOn hp.off off]
  simp only [norm,log_one,zero_sub,one_mul,sum_const,nsmul_eq_mul,mul_one,divg,sub_zero] at h
  simp only [Hfin,neg_mul,sum_neg_distrib]
  linarith

end Mass.Info
