import Covering.Sampling

/-! In each deficient row we may add the lightest t elements. -/
open Finset
noncomputable section
namespace Covers.Alter
variable {Y : Type} [DecidableEq Y] {N t Δ : ℕ}

lemma light (w : Y → ℝ) (R : Finset Y) (ht : t ≤ R.card) :
    ∃ T ⊆ R, T.card = t ∧ (R.card:ℝ)*(∑ x ∈ T, w x) ≤ t*(∑ x ∈ R, w x) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
  by_cases he : t = R.card
  · exact ⟨R,Subset.rfl,he.symm,by rw [he]⟩
  by_cases hz : t = 0
  · exact ⟨∅,empty_subset _,hz.symm,by simp [hz]⟩
  have hlt : t < R.card := by omega
  obtain ⟨y,hy,hm⟩ := R.exists_max_image w (card_pos.mp (by omega))
  have hs : (∑ x ∈ R, w x) ≤ R.card * w y := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul R w (w y) hm
  have hc : (R.erase y).card + 1 = R.card := card_erase_add_one hy
  obtain ⟨T,hT,hcT,h⟩ := ih (R.erase y) (erase_ssubset hy) (by omega)
  refine ⟨T,hT.trans (erase_subset _ _),hcT,?_⟩
  have hu : 0 < ((R.erase y).card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hf : ((R.erase y).card:ℝ)+1 = R.card := by exact_mod_cast hc
  have he : (∑ x ∈ R.erase y, w x) ≤ (R.erase y).card * w y := by
    linarith [sum_erase_add R w hy,congrArg (fun z : ℝ => z*w y) hf]
  have hm' : (∑ x ∈ T, w x) ≤ t*w y := by
    apply le_of_mul_le_mul_left _ hu
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)]
  rw [← hf,← sum_erase_add R w hy]
  linarith

variable [Fintype Y]

def degree (B : Finset (Finset Y)) (x : Y) := (B.filter fun R => x ∈ R).card

lemma degree_sum (B : Finset (Finset Y)) (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, degree B x ≤ Δ) :
    (∑ R ∈ B, ∑ x ∈ R, w x) ≤ Δ*∑ x, w x := by
  have hs (R : Finset Y) : (∑ x ∈ R, w x) = ∑ x, if x ∈ R then w x else 0 := by
    rw [← sum_filter,show univ.filter (fun x => x ∈ R) = R by ext; simp]
  simp_rw [hs]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul,if_pos (mem_univ _)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h x)) (hw x)

theorem patches (B : Finset (Finset Y)) (w : Y → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hr : ∀ R ∈ B, R.card = N) (h : ∀ x, degree B x ≤ Δ) (ht : t ≤ N) :
    ∃ T : Finset Y → Finset Y, (∀ R ∈ B, T R ⊆ R ∧ (T R).card = t) ∧
      (N:ℝ)*(∑ R ∈ B, ∑ x ∈ T R, w x) ≤ t*Δ*∑ x, w x := by
  have he (R : Finset Y) : ∃ U, R ∈ B → U ⊆ R ∧ U.card = t ∧
      (N:ℝ)*(∑ x ∈ U, w x) ≤ t*(∑ x ∈ R, w x) := by
    by_cases hb : R ∈ B
    · obtain ⟨U,hu,hc,hv⟩ := light w R (ht.trans_eq (hr R hb).symm)
      exact ⟨U,fun _ => ⟨hu,hc,by rwa [hr R hb] at hv⟩⟩
    exact ⟨∅,fun h => (hb h).elim⟩
  choose T hs using he
  refine ⟨T,fun R hR => ⟨(hs R hR).1,(hs R hR).2.1⟩,?_⟩
  rw [mul_sum]
  apply le_trans (sum_le_sum fun R hR => (hs R hR).2.2)
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (degree_sum B w hw h) (Nat.cast_nonneg _)

end Covers.Alter
