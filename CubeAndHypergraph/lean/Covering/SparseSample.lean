import Covering.SparseTriple

/-! A sample of linear size suffices. With r and the error fixed,
the expected number of discarded indices is bounded uniformly in n. -/
noncomputable section
open Finset Real Classical
namespace Covers.Partite
open Law Lower

variable {n k r m : ℕ} {ε : ℝ}

lemma total_fee (hn : 1 ≤ n) (hk : (r:ℝ)+2 ≤ ε^2/4*k) :
    (r:ℝ)^n * exp (-(ε^2/4)*((k*n:ℕ):ℝ)) ≤ 1/3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (r:ℝ) ≤ exp r := by linarith [add_one_le_exp r]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he n) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,Nat.cast_mul]
  apply le_trans (b:=exp (-2))
  · rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ n)]
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])

lemma total_waste (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hb : 3*(k:ℝ)^2 * scale r^3 ≤ ε*n) :
    ((k*n:ℕ):ℝ)^3 * scale r^3 / (n:ℝ)^r ≤ ε*((k*n:ℕ):ℝ)/3 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ scale r := by unfold scale; positivity
  have h : (n:ℝ)^3 ≤ (n:ℝ)^r := pow_le_pow_right₀ hp hr
  rw [Nat.cast_mul]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (k:ℝ)*n^3)]

lemma draw (hr : 3 ≤ r) (hn : 2*r ≤ n) (hk : (r:ℝ)+2 ≤ ε^2/4*k)
    (he : (r:ℝ)^2 ≤ ε*n) (hb : 3*(k:ℝ)^2 * scale r^3 ≤ ε*n)
    (hp : 0 < ε) (hs : ε ≤ 1/2) (hm : 0 < k*n) :
    ∃ w : Draw n r (k*n), fees ε w < 1 ∧ waste w < ε*((k*n:ℕ):ℝ) := by
  haveI : Nonempty (SubsetOf n r) := has_subsets (by omega)
  let P := copies (k*n) (flat (SubsetOf n r))
  let D := ε*((k*n:ℕ):ℝ)
  have hd : 0 < D := by unfold D; positivity
  have h1 : P.avg (fees ε) ≤ 1/3 :=
    (fee_mean (by omega) (by omega) he hp.le hs _).trans (total_fee (by omega) hk)
  have h2 : P.avg waste ≤ D/3 :=
    (waste_mean (by omega) hn he hs _).trans (total_waste hr (by omega) hb)
  have h3 : P.avg (fun w => fees ε w + waste w/D) < 1 := by
    rw [P.add,P.div]
    have : P.avg waste / D ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith)
    linarith
  by_contra! h
  apply h3.not_ge
  apply P.ge
  intro w
  by_cases hf : fees ε w < 1
  · have hf' : 0 ≤ fees ε w := sum_nonneg fun _ _ => (exp_pos _).le
    have hw : 1 ≤ waste w / D := (one_le_div hd).mpr (h w hf)
    linarith
  have : 0 ≤ waste w / D := div_nonneg (Nat.cast_nonneg _) hd.le
  linarith

def retained (w : Draw n r m) := univ.filter fun i => ¬ ruined w i

lemma retained_count {w : Draw n r m} (hw : waste w < ε*(m:ℝ)) :
    (1-ε)*(m:ℝ) < (retained w).card := by
  have hc := card_filter_add_card_filter_not (s:=univ) (ruined w)
  rw [card_univ,Fintype.card_fin] at hc
  have e : waste w + ((retained w).card:ℝ) = m := by
    unfold waste retained
    rw [← Nat.cast_add,hc]
  linarith

def restrict (w : Draw n r m) (i : ↥(retained w)) := (w i.val).val

lemma restrict_best {w : Draw n r m} (hr : 2 ≤ r) (hp : 0 < ε)
    (hs : ε ≤ 1/8) (hw : waste w < ε*(m:ℝ)) (hf : fees ε w < 1) :
    (best (restrict w) r:ℝ) < (chance r + 3*ε) * Fintype.card ↥(retained w) := by
  obtain ⟨f,hf'⟩ := attain (restrict w) (by omega : 0 < r)
  have hl : units (restrict w) f ≤ units (fun i => (w i).val) f := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  rw [← hf',Fintype.card_coe]
  apply ((Nat.cast_le.mpr hl).trans_lt (fee_limit hp hf f)).trans_le
  have h : chance r + 2*ε ≤ (chance r+3*ε)*(1-ε) := by
    have ht : chance r + 3*ε ≤ 1 := by linarith [chance_half hr]
    linarith [mul_le_mul_of_nonneg_right ht hp.le]
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ m)).trans
  rw [mul_assoc]
  have : 0 < chance r := chance_pos (by omega)
  exact mul_le_mul_of_nonneg_left (retained_count hw).le (by positivity)

end Covers.Partite
