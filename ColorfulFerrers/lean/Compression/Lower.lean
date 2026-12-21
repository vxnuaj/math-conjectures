import Compression.Levels
import Compression.Counting
import Compression.Power
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression


theorem level_power (m : ℕ) (hm : 0 < m) (a C : ℝ)
    (ha : 1 / ((m:ℝ)+1) < a) (hC : 0 < C) (M₀ : ℕ) :
    ∃ M n : ℕ, M₀ < M ∧ 0 < n ∧
      ∃ P : Rel (Shape m n), Ample univ P ∧
        ∀ (A : Finset (Label m n)) (F : Label m n → (Label m n → Prop) → Prop),
          A.card ≤ M → uses (V := Shape m n) none A F →
          C/(M:ℝ)^a < discrepancy P (extend (V := Shape m n) none F P) := by
  obtain ⟨n,hn,hM,B,hB,free,bd⟩ := large_free m hm a C ha hC M₀
  choose f hf using (fun l : Fin n => embed_level hm hn l)
  refine ⟨_,n,hM,hn,family f hB,family_ample f hB,?_⟩
  intro A F hA hF
  exact bd.trans_le (count_errors hn _ _ A hA B (force_error f hf hB free A F hF))

end Ferrers.Stab.Compression
