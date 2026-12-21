import Covering.Overlap

/-! Integral variables and the second factorial moment improve the
union bound for an iid image of a uniform family. -/
open Finset
noncomputable section
namespace Covers.Lower
open Law Classical

def flag (P : Prop) : ℝ := if P then 1 else 0
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

def unionCost (h : ℕ) (p : ℝ) := h*p - (h-1)*p^2

lemma union_compare {h : ℕ} (hh : 0 < h) {a p b : ℝ} (le : a ≤ p) (hp : p ≤ 1)
    (hb : b ≤ 1) (cost : b ≤ unionCost h a) : b ≤ unionCost h p := by
  have ge : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  by_cases h' : 1 ≤ (h-1:ℝ)*p
  · apply hb.trans
    unfold unionCost
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h')]
  apply cost.trans
  have hn : 0 ≤ (h:ℝ)-(h-1)*(p+a) := by
    have u := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ge)
    by_cases h₁ : h = 1
    · subst h; norm_num
    have : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
    linarith
  unfold unionCost
  linarith [mul_nonneg (sub_nonneg.mpr le) hn]

variable {I Z : Type} [Fintype I] [Fintype Z] (Q : Law Z)

def total (f : I → Z → ℝ) (z : Z) := ∑ i, f i z

theorem pair_moment (f : I → Z → ℝ) (p : ℝ) (mean : ∀ i, Q.avg (f i) = p)
    (diag : ∀ i z, f i z ≤ (f i z)^2)
    (pair : ∀ i j, p^2 ≤ Q.avg (fun z => f i z * f j z)) :
    Q.avg (total f) = Fintype.card I * p ∧
    Fintype.card I * (p + (Fintype.card I - 1)*p^2) ≤ Q.avg (fun z => (total f z)^2) := by
  have eq : Q.avg (total f) = Fintype.card I * p := by
    unfold total
    rw [Q.sum_avg]
    simp [mean]
  refine ⟨eq,?_⟩
  have e : Q.avg (fun z => (total f z)^2) =
      ∑ i, ∑ j, Q.avg (fun z => f i z*f j z) := by
    simp only [total,pow_two,sum_mul,mul_sum,Q.sum_avg]
    rw [sum_comm]
  rw [e, ← card_univ,← nsmul_eq_mul,← sum_const,card_univ]
  apply sum_le_sum
  intro i _
  have lb (j : I) : (if i = j then p-p^2 else 0) + p^2 ≤ Q.avg (fun z => f i z*f j z) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,sub_add_cancel,← mean]
      apply Q.mono
      intro z
      simpa only [pow_two] using diag i z
    simp only [if_neg h,zero_add]
    exact pair i j
  apply le_trans _ (sum_le_sum (s := univ) (fun j _ => lb j))
  rw [sum_add_distrib,sum_ite_eq,sum_const,if_pos (mem_univ _),card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem union_prob [Nonempty I] (P : I → Z → Prop) (p : ℝ)
    (mean : ∀ i, Q.avg (fun z => flag (P i z)) = p)
    (pair : ∀ i j, p^2 ≤ Q.avg (fun z => flag (P i z)*flag (P j z))) :
    Q.avg (fun z => flag (∃ i, P i z)) ≤ unionCost (Fintype.card I) p := by
  let f := fun i z => flag (P i z)
  let h : ℝ := Fintype.card I
  have hp : 0 < h := by unfold h; exact_mod_cast Fintype.card_pos (α := I)
  obtain ⟨a,b⟩ := pair_moment Q f p mean
    (by intro i z; unfold f flag; split <;> norm_num) pair
  have hi (z) : h * flag (∃ i, P i z) ≤ (h+1)*total f z - (total f z)^2 := by
    have u : total f z ≤ h := by
      apply (sum_le_sum (s := univ) (fun i _ => flag_one (P i z))).trans
      simp [h]
    by_cases he : ∃ i, P i z
    · rw [flag,if_pos he]
      obtain ⟨i,hi⟩ := he
      have l : 1 ≤ total f z := by
        apply le_trans _ (single_le_sum (s := univ) (f := fun j => f j z)
          (fun j _ => flag_nn _) (mem_univ i))
        simp [f,flag,hi]
      nlinarith
    push Not at he
    simp [total,f,flag,he]
  have upper := Q.mono hi
  rw [Q.smul,Q.sub,Q.smul,a] at upper
  apply le_of_mul_le_mul_left _ hp
  unfold unionCost
  dsimp [h] at *
  linarith

variable {W C B : Type} [Fintype W] [DecidableEq W] [Fintype C] [Nonempty C]
    [Fintype B] [Nonempty B]

lemma union_image (A : Finset (Finset W)) (a : Finset W) (ha : a ∈ A)
    (rank : ∀ x ∈ A, x.card = a.card) (F : B → Multiset C → Prop) :
    (flat (B × (W → C))).avg (fun y => flag (∃ i : ↥A, F y.1 (i.val.val.map y.2))) ≤
      unionCost A.card ((flat (B × (W → C))).avg (fun y => flag (F y.1 (a.val.map y.2)))) := by
  haveI : Nonempty ↥A := ⟨⟨a,ha⟩⟩
  let f (i : ↥A) (y : B × (W → C)) := F y.1 (i.val.val.map y.2)
  let p := (flat (B × (W → C))).avg (fun y => flag (F y.1 (a.val.map y.2)))
  have mn (i : ↥A) : (flat _).avg (fun y => flag (f i y)) = p := by
    unfold p
    rw [flat_pair,flat_pair]
    apply Law.congr
    intro x
    exact same_mean (rank i i.property) (fun z => flag (F x z))
  rw [← Fintype.card_coe]
  apply union_prob _ f p mn
  intro i j
  rw [← mn i,flat_pair,flat_pair]
  apply le_trans (rev_sq _ _)
  apply Law.mono
  intro x
  exact overlap ((rank i i.property).trans (rank j j.property).symm) (fun z => flag (F x z))

lemma flat_flag {T : Type} [Fintype T] [Nonempty T] (P : T → Prop) :
    (flat T).avg (fun z => flag (P z)) = (count P : ℝ) / Fintype.card T := by
  rw [avg,count_eq,card_filter,Nat.cast_sum]
  simp only [flat,flag,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,← mul_sum]
  ring
end Covers.Lower
