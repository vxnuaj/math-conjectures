import EvenKhintchine.SliceBridge

noncomputable section
namespace EK.Slice
open Real

variable {q k L B C D H N : ℝ}

theorem debit_lower (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    (1-q)*(1/k^2-17/10/k^4)-17/20*q/k^3 ≤ debit q k := by
  have h0 : 0 < k := by linarith
  have h1 := sub_nonneg.mpr hu
  have h2 : 0 ≤ 2-q := by linarith
  have h3 : 0 ≤ k^2-17/20*(k-1) := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (rpow_three hq hu hk).1 (mul_nonneg h1 (sq_nonneg k))
  have hv := mul_le_mul_of_nonneg_left (rpow_high hq.le hu h0.le) h2
  unfold debit farCoeff
  field_simp
  linarith only [ht,hv,mul_nonneg (mul_nonneg h1 hq.le) h3]

theorem margin_spare (hq : 0 < q) (hu : q ≤ 1) (hk : k=3 ∨ 5 ≤ k)
    (hl : 0 ≤ L) (hh : 0 ≤ H) : spare q L H k ≤ margin q L H k := by
  have h3 : 3 ≤ k := by rcases hk with rfl|h <;> linarith
  have ht : 7/8+(if k=3 then 8/5 else 12/5)*q ≤ k^q := by
    split
    · exact (rpow_three hq hu h3).2
    · exact rpow_five hq hu (hk.resolve_left (by assumption))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) hl)
    (mul_le_mul_of_nonneg_right (debit_lower hq hu h3) hh)

theorem margin_end (hq : 0 < q) (hu : q ≤ 1) (hk : 11 ≤ k)
    (h : Region L B C D) (hh : 0 ≤ initial N L B) (hn : N ≤ 38) :
    0 ≤ margin q L (initial N L B) k := by
  have h0 : 0 < k := by linarith
  have h3 : 3 ≤ k := by linarith
  have hl := h.nn.1
  have hH : initial N L B ≤ 70*L := by
    unfold initial
    linarith only [mul_le_mul_of_nonneg_right hn h.nn.2,h.c3,hl]
  have he : 0 ≤ 1/k^2-17/10/k^4 := by
    field_simp
    nlinarith
  have ht : -(1/100) ≤ debit q k := by
    refine le_trans ?_ (debit_lower hq hu h3)
    have hv : 17/20*q/k^3 ≤ 1/100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hu,pow_le_pow_left₀ (by norm_num) hk 3]
    linarith only [hv,mul_nonneg (sub_nonneg.mpr hu) he]
  unfold margin
  linarith only [mul_le_mul_of_nonneg_right ht hh,
    mul_le_mul_of_nonneg_right ((by linarith : 1 ≤ 1+q).trans (rpow_three hq hu h3).1) hl,
    hH,hl]

theorem ratio_power (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) :
    (k+1)^q ≤ k^q*(1+q/3) := by
  have h0 : 0 < k := by linarith
  have hh := rpow_high hq.le hu (by positivity : 0 ≤ (k+1)/k)
  rw [div_rpow (by positivity) h0.le] at hh
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  field_simp
  nlinarith

theorem margin_base (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) (h : Region L B C D) :
    29/20*L+(k+1)^q*B ≤ 16/5*k^q*L := by
  have h0 : 0 < k := by linarith
  have hl := h.nn.1
  have ht : 29/20 ≤ k^q*(16/5-(1+q/3)*(12/7)) := by
    have hg : 0 ≤ 16/5-(1+q/3)*(12/7) := by linarith
    linarith only [mul_le_mul_of_nonneg_right (rpow_three hq hu hk).1 hg,
      mul_nonneg hq.le (sub_nonneg.mpr hu),hq]
  linarith only [mul_le_mul_of_nonneg_right ht hl,
    mul_le_mul_of_nonneg_right (ratio_power hq hu hk) h.nn.2,
    mul_nonneg (show 0 ≤ k^q*(1+q/3) by positivity) h.c3]

theorem margin_step (hq : 0 < q) (hu : q ≤ 1) (hk : 3 ≤ k) (hn : 0 ≤ N)
    (h : Region L B C D) (hh : 0 ≤ initial N L B) :
    29/20*L + buffer q k*initial N L B -
      stepRatio N k*buffer q (k+2)*initial N L B ≤ margin q L (initial N L B) k := by
  have h0 : 0 < k := by linarith
  have hc : (1-stepRatio N k)*buffer q (k+2)*initial N L B ≤ (k+1)^q*B := by
    have ht : initial N L B ≤ (N+k)*B := by
      unfold initial
      linarith only [h.nn.1,h.nn.2,mul_le_mul_of_nonneg_right hk h.nn.2]
    unfold stepRatio
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (buffer_cap hu hk) hh,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (k+1)^q)]
  unfold margin
  linarith only [hc,margin_base hq hu hk h,
    mul_le_mul_of_nonneg_right (buffer_step hq hu hk) hh]

theorem extra_four (hn : 39 ≤ N) (hl : 0 ≤ L) :
    71/20*L ≤ firstFour N (fun _ => 29/20*L) := by
  have h0 : 0 ≤ N := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < common N by unfold common; positivity)
  rw [clear_four h0,← sub_nonneg]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  unfold fourNumerator common
  ring_nf
  positivity

theorem margin_initial (hq : 0 < q) (hu : q ≤ 1) (hn : 39 ≤ N)
    (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ initial N L B) :
    largeBudget q L B (initial N L B) ≤
      79/20*L+firstFour N (fun _ => 29/20*L)+stepRatio N 1*buffer q 3*initial N L B := by
  have ht : 0 ≤ buffer q 3 :=
    le_trans (by unfold rate;positivity) (buffer_three hq hu).1
  have he : (1-stepRatio N 1)*buffer q 3*initial N L B ≤ initialFee q*B := by
    have hg : 0 < N+1 := by linarith
    unfold stepRatio initial
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (buffer_three hq hu).2 (mul_nonneg hg.le hb),
      mul_nonneg ht hl]
  unfold largeBudget
  linarith only [he,extra_four hn hl,mul_le_mul_of_nonneg_right (buffer_three hq hu).1 hh]

end EK.Slice
