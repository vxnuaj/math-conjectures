import Covering.LightSet
import Covering.Confidence

/-! Weighted alterations. The local degree controls the average price
of repairs, with no bound on the number of tests in the whole host. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Covers.Alter

variable {Y : Type} [Fintype Y] [DecidableEq Y] {N Δ t : ℕ} {p z u : ℝ}

def failed (t : ℕ) (R : Finset Y) (s : Y → Bool) :=
  (R.filter fun x => s x).card < t

lemma failure (R : Finset Y) (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (h : (1+u)*((t:ℝ)+z/u) ≤ p*R.card) :
    risk (fun _ => p) (failed t R) ≤ exp (-z) := by
  have he := Cube.Focus.test_bound R id (fun _ => 1) (Function.injective_id.injOn)
    hp hu.le (show (0:ℝ) < 1 by norm_num) (by simp) (z/u)
  rw [div_one,mul_div_cancel₀ _ hu.ne'] at he
  apply le_trans _ he
  unfold risk
  apply sum_le_sum
  intro s _
  have hm := mass_nonneg (X := Y) (fun _ => hp) s
  split
  next hf =>
    have hb : (∑ i ∈ R, Cube.bit s i) = ((R.filter fun x => s x).card:ℝ) := by
      unfold Cube.bit
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he' : (t:ℝ)+z/u ≤ (R.card:ℝ)*Cube.Focus.slope p u := by
      rw [Cube.Focus.slope,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    simp only [id,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,hb]
    rw [if_pos (by linarith [show ((R.filter fun x => s x).card:ℝ) < t by exact_mod_cast hf])]
  split <;> first | exact le_rfl | exact hm

def repair (B : Finset (Finset Y)) (T : Finset Y → Finset Y) (t : ℕ)
    (s : Y → Bool) : Finset Y :=
  (univ.filter fun x => s x) ∪ (B.filter fun R => failed t R s).biUnion T

lemma hits (B : Finset (Finset Y)) (T : Finset Y → Finset Y)
    (ht : ∀ R ∈ B, T R ⊆ R ∧ (T R).card = t) (s : Y → Bool)
    (R) (hr : R ∈ B) : t ≤ (repair B T t s ∩ R).card := by
  by_cases hf : failed t R s
  · apply (ht R hr).2.ge.trans
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr
      ⟨R,mem_filter.mpr ⟨hr,hf⟩,hx⟩),(ht R hr).1 hx⟩
  apply (le_of_not_gt hf).trans
  apply card_le_card
  intro x hx
  exact mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩),
    (mem_filter.mp hx).1⟩

lemma repair_cost (B : Finset (Finset Y)) (T : Finset Y → Finset Y)
    (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (s : Y → Bool) :
    ∑ x ∈ repair B T t s, w x ≤ value w s +
      ∑ R ∈ B, if failed t R s then ∑ x ∈ T R, w x else 0 := by
  have eq (A : Finset Y) : (∑ x ∈ A, w x) = ∑ x, if x ∈ A then w x else 0 := by
    rw [← sum_filter,show univ.filter (fun x => x ∈ A) = A by ext; simp]
  rw [← sum_filter (fun R => failed t R s),value]
  simp_rw [eq]
  rw [sum_comm (s := B.filter _),← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hw' := hw x
  have hn (R : Finset Y) (_ : R ∈ B.filter fun R => failed t R s) :
      0 ≤ if x ∈ T R then w x else 0 := by split <;> trivial
  by_cases hx : x ∈ repair B T t s
  · rw [if_pos hx]
    rcases mem_union.mp hx with h|h
    · rw [if_pos (mem_filter.mp h).2]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    obtain ⟨R,hr,hx⟩ := mem_biUnion.mp h
    have k := single_le_sum hn hr
    rw [if_pos hx] at k
    exact k.trans (le_add_of_nonneg_left (by split <;> trivial))
  rw [if_neg hx]
  exact add_nonneg (by split <;> trivial) (sum_nonneg hn)

lemma sampling (B : Finset (Finset Y)) (T : Finset Y → Finset Y)
    (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (h : ∀ R ∈ B, (1+u)*((t:ℝ)+z/u) ≤ p*R.card) :
    ∃ s, (∑ x ∈ repair B T t s, w x) ≤ p*∑ x, w x +
      exp (-z)*(∑ R ∈ B, ∑ x ∈ T R, w x) := by
  let g := fun _ : Y => p
  let F := fun s => ∑ x ∈ repair B T t s, w x
  let K := p*(∑ x, w x) + exp (-z)*(∑ R ∈ B, ∑ x ∈ T R, w x)
  have hp' : ∀ y, g y ∈ Set.Icc (0:ℝ) 1 := fun _ => hp
  have he : (∑ s, mass g s * F s) ≤ K := by
    apply le_trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (repair_cost B T w hw s)
      (mass_nonneg hp' s))
    simp_rw [mul_add]
    rw [sum_add_distrib,expected,mean]
    unfold K
    apply add_le_add
    · unfold g
      rw [← sum_mul,mul_comm]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro R hr
    rw [← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (failure R hp hu (h R hr))
      (sum_nonneg fun x _ => hw x))
    rw [risk,sum_mul]
    exact sum_le_sum fun s _ => by by_cases hs : failed t R s <;> simp [hs,g]
  by_contra! hn
  obtain ⟨s,hs⟩ : ∃ s, 0 < mass g s := by
    by_contra! hn'
    have h' := sum_nonpos (s := univ) (f := mass g) (fun i _ => hn' i)
    rw [mass_total] at h'
    norm_num at h'
  have hy : (∑ s, mass g s*K) < ∑ s, mass g s * F s := by
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i).le (mass_nonneg hp' i))
      ⟨s,mem_univ _,mul_lt_mul_of_pos_left (hn s) hs⟩
  rw [← sum_mul,mass_total,one_mul] at hy
  exact (not_lt_of_ge he) hy

end Covers.Alter
