import EvenKhintchine.Crossing
import EvenKhintchine.Localization

noncomputable section
open Finset Filter Topology
namespace EK.Transition
variable {m n : ℕ}

def offset (a : Fin n → ℝ) := fun i => Real.sqrt n * |a i| - 1

theorem offset_quartic (a : Fin n → ℝ) :
    quartic (offset a) = (n:ℝ)^2 * defect a := by
  unfold quartic defect offset
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [← mul_pow,← mul_pow]
  congr 1
  rw [show (Real.sqrt n * |a i| - 1) * (2+(Real.sqrt n * |a i| - 1)) =
    (Real.sqrt n)^2 * |a i|^2-1 by ring,Real.sq_sqrt hn.le,sq_abs]
  field_simp

theorem flat_cost_le (a : Fin (m+1) → ℝ) :
    ((m+1:ℕ):ℝ)^2 * cost a (flat (m+1)) ≤ 2 * quartic (offset a) := by
  let n := (m+1:ℕ)
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hs : 0 < Real.sqrt n := by positivity
  have hm := mass_le_quartic (offset a) (by intro i; unfold offset; simp; positivity)
  have hc : (n:ℝ)^2 * cost a (flat n) = quartic (offset a) + mass (offset a) := by
    rw [offset_quartic,cost,mul_add]
    congr 1
    · simp only [flat,div_pow,one_pow,Real.sq_sqrt hn.le,defect];rfl
    rw [mass,mul_div_assoc',show (n:ℝ)^2 = (n:ℝ)*n by ring]
    rw [mul_assoc,mul_div_cancel_left₀ _ hn.ne',mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold flat offset
    change (n:ℝ) * (|a i| - 1 / Real.sqrt n)^2 = (Real.sqrt n * |a i| - 1)^2
    rw [show Real.sqrt n * |a i| - 1 = Real.sqrt n * (|a i| - 1 / Real.sqrt n) by field_simp,
      mul_pow,Real.sq_sqrt hn.le]
  change (n:ℝ)^2 * cost a (flat n) ≤ 2 * quartic (offset a)
  linarith only [hc,hm]

theorem dist_bound (a : Fin (m+1) → ℝ) :
    ((m+1:ℕ):ℝ)^2 * dist a ≤ 2 * quartic (offset a) := by
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans (flat_cost_le a)

theorem defect_as_sum (hn : 0 < n) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    defect a = (∑ i, (a i^2)^2) - 1/(n:ℝ) := by
  simp only [defect,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ha,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem padded_defect (hn : 0 < n) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    defect a ≤ defect (Fin.cons (0:ℝ) a) := by
  rw [defect_as_sum hn a ha,defect_as_sum (by omega) _ (by simpa [Fin.sum_univ_succ] using ha)]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by push_cast;linarith)) _

def loss (a : Fin (m+1) → ℝ) (p : ℝ) :=
  ((m+1:ℕ):ℝ)^2 * (Best m p - moment a p) / (p-2)

def shift (m : ℕ) (p : ℝ) :=
  ((m+1:ℕ):ℝ)^2 * (moment (flat (m+2)) p - moment (flat m) p) / (p-2)

theorem coercive {p : ℝ} (hp : 2 < p) (hs : Stability (m+2) p)
    (a : Fin (m+1) → ℝ) (ha : ∑ i, a i^2 = 1) :
    quartic (offset a)/10000 ≤ loss a p + shift m p := by
  have hh := hs (Fin.cons 0 a) (by simpa [Fin.sum_univ_succ] using ha)
  rw [moment_zero_cons] at hh
  have ht := mul_le_mul_of_nonneg_left (padded_defect (by omega) a ha) (sub_nonneg.mpr hp.le)
  have hm := le_max_right (moment (flat (m+1)) p) (moment (flat m) p)
  rw [offset_quartic,loss,shift,← add_div,le_div_iff₀ (by linarith)]
  rw [← mul_add,div_mul_eq_mul_div,mul_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold Best
  linarith only [hh,ht,hm]

/-- The three real estimates required from the integral analysis, without
any assertion that the asymptotic estimates are already available. -/
structure Estimates (m : ℕ) (p B δ κ : ℝ) : Prop where
  deletions : shift m p ≤ B
  nearby : ∀ a : Fin (m+1) → ℝ, ∑ i, a i^2 = 1 →
    (mass (offset a) ≤ δ ∨ ∃ j, deletedCost (offset a) j ≤ δ) →
    κ * (((m+1:ℕ):ℝ)^2 * dist a) ≤ loss a p
  profile : ∀ a : Fin (m+1) → ℝ, ∑ i, a i^2 = 1 → quartic (offset a) ≤ 20000*B →
    ∃ r t : ℝ, 1/2 ≤ r ∧ κ ≤ t ∧
      t*(quartic (offset a) + r*waveCost (offset a) - min r 1 - δ/16) ≤ loss a p

def coefficient (B δ κ : ℝ) := min (1/40000) (min κ (κ*δ/(640000*B)))

theorem regions {p B δ κ : ℝ} (hp : 2 < p) (hB : 0 < B) (hd : 0 < δ) (hk : 0 < κ)
    (hs : Stability (m+2) p) (h : Estimates m p B δ κ) :
    Gap m (coefficient B δ κ) p := by
  intro a ha
  have hn : 0 < ((m+1:ℕ):ℝ)^2 := by positivity
  have hx : 0 ≤ ((m+1:ℕ):ℝ)^2 * dist a := mul_nonneg hn.le (dist_nonneg _)
  suffices coefficient B δ κ * (((m+1:ℕ):ℝ)^2 * dist a) ≤ loss a p by
    rw [loss,le_div_iff₀ (sub_pos.mpr hp)] at this
    apply le_of_mul_le_mul_left _ hn
    linarith only [this]
  have hq := dist_bound a
  by_cases hc : quartic (offset a) ≤ 20000*B
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
    by_cases hl : mass (offset a) ≤ δ ∨ ∃ j, deletedCost (offset a) j ≤ δ
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans (h.nearby _ ha hl)
    obtain ⟨r,t,hr,ht,he⟩ := h.profile a ha hc
    obtain ⟨j,-,hj⟩ := localized_shape (offset a) (by
      intro i;unfold offset;simp; positivity) (show 0 ≤ r by linarith)
    have hl' : δ ≤ min (mass (offset a)) (deletedCost (offset a) j) :=
      le_min (le_of_not_ge fun e => hl (.inl e)) (le_of_not_ge fun e => hl (.inr ⟨j,e⟩))
    have hm : (1:ℝ)/2 ≤ min r 1 := le_min hr (by norm_num)
    have hm' := mul_le_mul hm hl' hd.le (by linarith)
    have hz : δ/16 ≤ quartic (offset a) + r*waveCost (offset a) - min r 1 - δ/16 :=
      by linarith only [hm',hj]
    have hy := mul_le_mul ht hz (by positivity) (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx) (le_trans ?_ (hy.trans he))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show ((m+1:ℕ):ℝ)^2 * dist a ≤ 40000*B
      by linarith only [hq,hc]) (mul_nonneg hk.le hd.le)]
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)
  linarith only [hq,hc,h.deletions,coercive hp hs a ha]
end EK.Transition
