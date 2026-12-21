import Covering.SmallRows
import Covering.PairCost

/-! One level of the color reduction. The palette size can be chosen
independently of the ambient dimension. -/
open Finset Classical Covers.Alter
noncomputable section
namespace Cube.Compress

variable {q d n l t s : ℕ} [NeZero q] {z : ℝ}

theorem compress (hl : 2 ≤ l) (hd : l ≤ d) (hn : d ≤ n) (ht : 0 < t)
    (hu : t ≤ number q (d-2) (l-2)) (hs : 0 < s) (hz : 0 < z) :
    fee q n d l t ≤ price t (s.choose (d-l)) z +
      (d.choose 2:ℝ)/s * fee q (n-2) (d-2) (l-2) t := by
  haveI : NeZero s := ⟨hs.ne'⟩
  obtain ⟨f,hf⟩ := coloring (Fin n) (Fin s)
  rw [Fintype.card_fin,Fintype.card_fin] at hf
  have hnu := hu.trans (pair_le q hl hd)
  obtain ⟨S,hS,hi,hc⟩ := distinct f ht hnu hz
  rw [Fintype.card_fin,layer_card,Fintype.card_fin] at hc
  obtain ⟨T,hT,hb,hj⟩ := backup f hf hl (hd.trans hn) hu
  have hj' := backup_cost hs hl (hd.trans hn) hj
  have hp : 0 < (number q d l:ℝ) := Nat.cast_pos.mpr (number_pos hd)
  rw [fee,mul_comm,← le_div_iff₀ hp,density_bound hn hd hnu]
  refine ⟨S ∪ T,union_subset hS hT,?_,?_⟩
  · intro D hD x
    by_cases b : Set.InjOn f ↑D
    · exact (hi D hD b x).trans (card_le_card (inter_subset_inter subset_union_left Subset.rfl))
    exact (hb D hD b x).trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
  rw [layer_card,Fintype.card_fin,div_mul_eq_mul_div,le_div_iff₀ hp,add_mul,mul_comm]
  apply le_trans _ (add_le_add hc hj')
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le S T) hp.le

end Cube.Compress
