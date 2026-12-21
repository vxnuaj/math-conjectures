import EvenKhintchine.LogSign

noncomputable section
namespace EK.Simplex
open Real Set Cube
variable {n : ℕ} {a t : ℝ} {i j : Fin n}

def logTop (a t : ℝ) :=
  weight (1+a*t) + weight (1-a*t) + (2*a/(1-a))*weight ((1-a)*t)
def logPath (a t : ℝ) := logTop a t / den a t - log (den a t) / 2

theorem logPath_curve (hn : 3 ≤ n) (hij : i ≠ j) (t : ℝ) :
    score (curve i j t) = logPath (alpha n) t := by
  have hd : 0 < energy (raw i j t) := by
    rw [raw_energy hn hij];exact den_pos (alpha_mem hn).1.le t
  have h0 := sub_pos.mpr (alpha_mem hn).2
  have hh := score_scaled (raw i j t) hd
  rw [raw_energy hn hij] at hh
  unfold curve
  rw [hh,score,raw,triple_sum hij,logPath,logTop,
    ← alpha_rel hn,mul_div_cancel_right₀ _ h0.ne']
  simp only [weight,neg_sq,log_neg_eq_log]

theorem logPath_deriv (ha : a ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (logPath a) (4*a*logSign a t/(den a t)^2) t := by
  have hd := hasDerivAt_id' t
  have h0 := sub_pos.mpr ha.2
  have h1 := (weight_deriv (1+a*t)).comp t ((hd.const_mul a).const_add 1)
  have h2 := (weight_deriv (1-a*t)).comp t ((hd.const_mul a).const_sub 1)
  have h3 := ((weight_deriv ((1-a)*t)).comp t (hd.const_mul (1-a))).const_mul (2*a/(1-a))
  have hn : HasDerivAt (den a) (4*a*t) t := by
    convert! ((((hd.pow 2).const_mul a).const_add 1).const_mul 2) using 1
    ring
  have hp := den_pos ha.1.le t
  have ht : HasDerivAt (fun x => logTop a x) _ t := (h1.add h2).add h3
  convert! (ht.div hn hp.ne').sub ((hn.log hp.ne').div_const 2) using 1
  unfold logTop weight logSign
  field_simp
  unfold den
  ring

theorem logPath_extreme (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hm : ∀ x, logPath a x ≤ logPath a t) : t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · exact .inl h.symm
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · exact .inr h'
  have ht' := mem_Ioo.mpr ⟨h,h'⟩
  have h1 : IsLocalMax (logPath a) t := Filter.Eventually.of_forall hm
  have h2 := h1.hasDerivAt_eq_zero (logPath_deriv ha t)
  have hp := den_pos ha.1.le t
  have ha' := ha.1
  have hz := (mul_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right
    (by positivity))).resolve_left (by positivity)
  obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_slope (logPath a)
    (fun x => 4*a*logSign a x/(den a x)^2) h'
    (fun b _ => (logPath_deriv ha b).continuousAt.continuousWithinAt)
    (fun b _ => logPath_deriv ha b)
  have h3 := logSign_after ha ht' hz hz'
  have h4 := den_pos ha.1.le z
  have h5 : 0 < (logPath a 1 - logPath a t)/(1-t) := he ▸ (by positivity :
    0 < 4*a*logSign a z/(den a z)^2)
  exact (h5.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm 1)) (sub_nonneg.mpr h'.le))).elim

theorem LogOpt.form {a : Fin n → ℝ} (hn : 3 ≤ n) (ha : LogOpt a) :
    PairForm a ∨ VertexForm a := by
  obtain ⟨b,hb,i,j,w,hw,h⟩ := ha.orient hn
  have hs : LogOpt b := hb.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.neg)
  obtain ⟨t,ht,he⟩ := h.curve_eq hn hs.1 hw
  have hm (x) : logPath (alpha n) x ≤ logPath (alpha n) t := by
    rw [← logPath_curve hn h.distinct,← logPath_curve hn h.distinct,← he]
    exact hs.2 _ (curve_unit hn h.distinct x)
  have he' : a = curve i j t ∨ a = -curve i j t := by
    rw [← he];rcases hb with rfl|rfl <;> simp
  rcases logPath_extreme (alpha_mem hn) ht hm with rfl|rfl
  · rw [curve_zero] at he'
    exact .inl ⟨i,j,h.distinct,he'⟩
  · rw [curve_one hn] at he'
    exact .inr ⟨i,he'⟩
end EK.Simplex
