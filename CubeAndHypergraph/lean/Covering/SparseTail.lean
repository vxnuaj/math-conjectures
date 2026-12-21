import Covering.SparsePalette

/-! An exponential penalty for each overlarge cut of a random sample. -/
open Finset Real Classical
noncomputable section
namespace Covers.Partite
open Law Lower

variable {T : Type} [Fintype T] {n r m : ℕ} {ε p : ℝ}

def copies (m : ℕ) (P : Law T) := joint (Ω:=fun _ : Fin m => T) (fun _ => P)

lemma penalty (P : Law T) (X : T → ℝ) (hX : ∀ t, X t ∈ Set.Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (hm : P.avg X ≤ p+ε) :
    P.avg (fun t => exp (ε/2*(X t - (p+2*ε)))) ≤ exp (-(ε^2/4)) := by
  let u := ε/2
  have hu : 0 ≤ u := by unfold u; positivity
  have h (t : T) : exp (ε/2*(X t-(p+2*ε))) ≤
      exp (u*(1-(p+2*ε))) * (1 - (1-u)*(u*(1-X t))) := by
    rw [show ε/2*(X t-(p+2*ε)) = u*(1-(p+2*ε)) + -(u*(1-X t)) by unfold u;ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact Sample.exp_small (mul_nonneg hu (sub_nonneg.mpr (hX t).2))
      (mul_le_of_le_one_right hu (by linarith [(hX t).1]))
  apply (P.mono h).trans
  rw [P.smul,P.sub,P.const,P.smul,P.smul,P.sub,P.const]
  apply (mul_le_mul_of_nonneg_left (show 1-(1-u)*(u*(1-P.avg X)) ≤
      exp (-((1-u)*(u*(1-P.avg X)))) by linarith [add_one_le_exp (-((1-u)*(u*(1-P.avg X))))])
      (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  unfold u
  have hx := P.nn (f:=X) fun t => (hX t).1
  linarith [mul_le_mul_of_nonneg_left hm he,mul_nonneg (sq_nonneg ε) hx]

lemma repeated (P : Law T) (X : T → ℝ) (hX : ∀ t, X t ∈ Set.Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (hm : P.avg X ≤ p+ε) (m : ℕ) :
    (copies m P).avg (fun w => exp (ε/2*((∑ i, X (w i)) - (p+2*ε)*m))) ≤
      exp (-(ε^2/4)*m) := by
  let Y := fun t => exp (ε/2*(X t - (p+2*ε)))
  have e (w : Fin m → T) :
      exp (ε/2*((∑ i, X (w i)) - (p+2*ε)*m)) = ∏ i, Y (w i) := by
    unfold Y
    rw [← exp_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (m:ℝ)]
  have l : (copies m P).avg (fun w => ∏ i, Y (w i)) = (P.avg Y)^m := by
    simp only [copies,avg,joint]
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (t : T) => P.p t * Y t),prod_const,card_univ,Fintype.card_fin]
  simp_rw [e]
  rw [l,mul_comm (-(ε^2/4)),exp_nat_mul]
  exact pow_le_pow_left₀ (P.nn fun t => (exp_pos _).le) (penalty P X hX he hm) _

def fees (ε : ℝ) (w : Fin m → SubsetOf n r) :=
  ∑ f : Fin n → Fin r, exp (ε/2*((units (fun i => (w i).val) f:ℝ) - (chance r+2*ε)*m))

lemma fee_limit {w : Fin m → SubsetOf n r} (he : 0 < ε) (hf : fees ε w < 1)
    (f : Fin n → Fin r) : (units (fun i => (w i).val) f:ℝ) < (chance r+2*ε)*m := by
  unfold fees at hf
  have h := (single_le_sum (f:=fun f : Fin n → Fin r =>
    exp (ε/2*((units (fun i => (w i).val) f:ℝ) - (chance r+2*ε)*m)))
    (fun i _ => (exp_pos _).le) (mem_univ f)).trans_lt hf
  rw [exp_lt_one_iff] at h
  exact sub_neg.mp (neg_of_mul_neg_right h (by positivity))

variable [Nonempty (SubsetOf n r)]

lemma fee_mean (hr : 2 ≤ r) (hn : r ≤ n) (he : (r:ℝ)^2 ≤ ε*n)
    (hp : 0 ≤ ε) (hs : ε ≤ 1/2) (m : ℕ) :
    (copies m (flat (SubsetOf n r))).avg (fees ε) ≤ (r:ℝ)^n * exp (-(ε^2/4)*m) := by
  unfold fees
  rw [sum_avg]
  apply le_trans (b:=∑ _ : Fin n → Fin r, exp (-(ε^2/4)*m))
  swap
  · simp
  apply sum_le_sum
  intro f _
  have h := repeated _ _ (fun _ => ⟨flag_nn _,flag_one _⟩) hp (palette_prob hr hn he hs f) m
  simp_rw [sum_flag] at h
  exact h

end Covers.Partite
