/- Augmented rounding at tied demands. The third path used in the target need not be
   the third path used in a decomposition of the rounded total. -/
import Msverify.K3.Live.Direct

namespace Msverify.K3.Augment

open Q2.JointFractional

variable {W E : Type*} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
  {u v : E → W} {I : K3Instance u v} (Y : K3FractionalFlow u v I)
  (Q : DirectedPath u v I.source (I.terminal 2))

def Threads : Prop :=
  ∀ P : DirectedPath u v I.source (I.terminal 2),
    ∀ e, P.flow e = 1 → I.d2 + I.d3 < Y.aggregate e → Q.flow e = 1

/-- Include equality and require support in the initial light flow. -/
def Strong : Prop :=
  (∀ e, Q.flow e = 1 → 0 < Y.commodity 2 e) ∧
  ∀ P : DirectedPath u v I.source (I.terminal 2),
    ∀ e, P.flow e = 1 → I.d2 + I.d3 ≤ Y.aggregate e → Q.flow e = 1

noncomputable def target (e : E) : ℝ :=
  (Y.aggregate e + (I.d2 - I.d3) * Q.flow e) / I.d2

def Box (N : E → ℤ) : Prop :=
  ∀ e, ⌊target Y Q e⌋ ≤ N e ∧ N e ≤ ⌈target Y Q e⌉

/-- No requirement that the light path in the decomposition equal Q. -/
def Works : Prop :=
  ∃ N, Box Y Q N ∧ ∃ p : Routing u v I.source I.terminal,
    pathLoad p = N ∧ FinalGood u v Y p

omit [Fintype W] in
theorem threads_of_strong (h : Strong Y Q) : Threads Y Q :=
  fun P e he hx => h.2 P e he hx.le

/-- Every prescribed path permits some rounded count. -/
theorem rounded (he : I.d1 = I.d2) :
    ∃ p : Routing u v I.source I.terminal, Box Y Q (pathLoad p) := by
  have hb : ∑ w, allBalance I.source I.terminal w = 0 := by
    simp [allBalance,Finset.sum_add_distrib,sum_endpointBalance]
  have bal (S : Finset W) : (∑ w ∈ S, div u v (target Y Q) w) * I.d2 =
      I.d2 * (∑ w ∈ S, allBalance I.source I.terminal w : ℤ) := by
    have eq := Direct.balance Y S
    have path := crossing_identity u v Q.flow S
    simp_rw [Q.div_flow] at path
    rw [sum_endpointBalance] at path
    rw [crossing_identity] at eq ⊢
    simp only [target,Direct.z,ForcedFull.mass,he,sub_self,zero_mul,sub_zero,
      ← Finset.sum_div,← sub_div,div_mul_cancel₀ _ I.d2_pos.ne',
      Finset.sum_add_distrib,← Finset.mul_sum,← Int.cast_sum] at eq ⊢
    have hp := congrArg (fun z : ℤ => (I.d3 - I.d2) * (z : ℝ)) path
    split_ifs at * <;> push_cast at * <;> linarith
  obtain ⟨N,hn,hd⟩ := Caps.near (tail := u) (head := v) (target Y Q) _ hb (by
    intro S
    rw [← mul_lt_mul_iff_left₀ I.d2_pos,add_mul,bal]
    linarith [I.d2_pos])
  have nn (e) : 0 ≤ N e := by
    apply (Int.floor_nonneg.mpr _).trans (hn e).1
    exact div_nonneg (add_nonneg ((Y.isFractional u v).1 e)
      (mul_nonneg (sub_nonneg.mpr I.d3_le_d2)
        (by exact_mod_cast Q.flow_nonneg e))) I.d2_pos.le
  obtain ⟨p,hp⟩ := three_paths I.dag I.terminal_ne_source nn hd
  exact ⟨p,by rw [hp]; exact hn⟩

/-- Exactly one local pattern can break the discrepancy bound. -/
theorem good_iff (he : I.d1 = I.d2) (ht : Threads Y Q)
    (p : Routing u v I.source I.terminal) (hb : Box Y Q (pathLoad p)) :
    FinalGood u v Y p ↔ ∀ e, Q.flow e = 1 → I.d3 < Y.aggregate e →
      Y.aggregate e < I.d2 → (p 0).flow e + (p 1).flow e ≤ 1 := by
  apply forall_congr'
  intro e
  have hlo := (div_lt_iff₀ I.d2_pos).mp (Int.floor_le_iff.mp (hb e).1)
  have hup := (lt_div_iff₀ I.d2_pos).mp (Int.le_ceil_iff.mp (hb e).2)
  have hcov := ht (p 2) e
  have hnn := (Y.isFractional u v).1 e
  have htot := Direct.total_bound Y e
  have hsmall := I.d3_pos
  have horder := I.d3_le_d2
  unfold pathLoad at hlo hup
  rw [routingLoad,Fin.sum_univ_three,abs_le]
  change -I.d1 ≤ I.d1 * ((p 0).flow e : ℝ) + I.d2 * ((p 1).flow e : ℝ) +
    I.d3 * ((p 2).flow e : ℝ) - Y.aggregate e ∧
    I.d1 * ((p 0).flow e : ℝ) + I.d2 * ((p 1).flow e : ℝ) +
    I.d3 * ((p 2).flow e : ℝ) - Y.aggregate e ≤ I.d1 ↔ _
  rcases (p 0).flow_eq_zero_or_one e with ha|ha <;>
    rcases (p 1).flow_eq_zero_or_one e with hb'|hb' <;>
    rcases (p 2).flow_eq_zero_or_one e with hc|hc <;>
    rcases Q.flow_eq_zero_or_one e with hq|hq <;>
    norm_num [ha,hb',hc,hq] at hlo hup hcov ⊢ <;> grind

end Msverify.K3.Augment
