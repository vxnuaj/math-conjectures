import Compression.Lower
import Compression.Stair
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression

/-- No larger power of the sample size gives a uniform error estimate, even
on ample inputs and with the sampled labels chosen after seeing the array. -/
theorem sharp (d : ℕ) (hd : 2 ≤ d) (a C : ℝ)
    (ha : 1 / ((d:ℝ)-1) < a) (hC : 0 < C) (M₀ : ℕ) :
    ∃ M n : ℕ, M₀ < M ∧ ∃ hn : 0 < n,
      Fintype.card (Axis (d-2)) = d ∧
      ∃ P : Rel (Shape (d-2) n), Ample univ P ∧
      ∀ (A : Finset (Label (d-2) n))
        (F : Label (d-2) n → (Label (d-2) n → Prop) → Prop),
        A.card ≤ M → uses (V := Shape (d-2) n) none A F →
        C/(M:ℝ)^a < distEdit (uniform (d-2) hn) P (extend none F P) := by
  have card : Fintype.card (Axis (d-2)) = d := by
    simp only [Axis, Fintype.card_option,Fintype.card_fin]; omega
  have lower : ∃ M n : ℕ, M₀ < M ∧ 0 < n ∧
      ∃ P : Rel (Shape (d-2) n), Ample univ P ∧
      ∀ (A : Finset (Label (d-2) n))
        (F : Label (d-2) n → (Label (d-2) n → Prop) → Prop),
        A.card ≤ M → uses (V := Shape (d-2) n) none A F →
        C/(M:ℝ)^a < discrepancy P (extend none F P) := by
    rcases hd.eq_or_lt with e|e
    · subst d
      obtain ⟨M,hM,g⟩ := stair_power a C (by norm_num at ha;exact ha) hC M₀
      exact ⟨M,2*M+2,hM,by omega,g⟩
    apply level_power (d-2) (by omega) a C _ hC M₀
    rw [Nat.cast_sub hd,Nat.cast_ofNat,show (d:ℝ)-2+1 = d-1 by ring]
    exact ha
  obtain ⟨M,n,hM,hn,P,hp,h⟩ := lower
  refine ⟨M,n,hM,hn,card,P,hp,fun A F hA hF => ?_⟩
  rw [← discrepancy_eq_distEdit hn]
  exact h A F hA hF

end Ferrers.Stab.Compression
