import EvenKhintchine.Tetrahedron

noncomputable section
namespace EK.Tetrahedron
open Real Set Finset Simplex Cube Transition
variable {p q : ℝ}

theorem best_eq (hp : 2 < p) : Best 2 p = (2:ℝ)^p/4 * best 4 p := by
  rw [Best,triple_value,double_value hp,best,mul_max_of_nonneg _ _ (by positivity),max_comm]

theorem crossing (h : Switch 4 q) (hu : q < 3) : Crossing 2 q := by
  refine ⟨⟨h.1,hu⟩,fun p hp hpq => ?_,?_,fun p hq _ => ?_⟩
  · rw [triple_value,double_value hp]
    exact mul_lt_mul_of_pos_left (h.2.1 _ hp hpq) (by positivity)
  · rw [triple_value,double_value h.1,h.2.2.1]
  · rw [triple_value,double_value (h.1.trans hq)]
    exact mul_lt_mul_of_pos_left (h.2.2.2 p hq) (by positivity)

theorem classify (h : Switch 4 q) (hp : 2 < p) : Classification 2 q p := by
  intro a ha
  obtain ⟨hb,he⟩ := Simplex.classification (by decide) hp (embed a) (feasible ha)
  have hpos : 0 < (2:ℝ)^p/4 := by positivity
  refine ⟨?_,fun ht => ?_,?_⟩
  · rw [embed_moment,best_eq hp]
    exact mul_le_mul_of_nonneg_left hb hpos.le
  · rw [embed_moment,best_eq hp] at ht
    rcases he.mp (mul_left_cancel₀ hpos.ne' ht) with ⟨hn,-⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · contradiction
    · exact .inr ⟨le_of_not_gt fun hl => (h.2.2.2 _ hl).not_ge h1,pair_preimage ha h2⟩
    · exact .inl ⟨le_of_not_gt fun hl => (h.2.1 _ hp hl).not_ge h1,vertex_preimage h2⟩
  · rw [best_eq hp,best]
    rintro (⟨hl,hf⟩|⟨hl,hf⟩)
    · rw [flat_eq hf,triple_value,max_eq_right]
      rcases eq_or_lt_of_le hl with rfl|hl
      · exact h.2.2.1.symm.le
      · exact (h.2.2.2 _ hl).le
    · rw [padded_eq hf,double_value hp,max_eq_left]
      rcases eq_or_lt_of_le hl with rfl|hl
      · exact h.2.2.1.le
      · exact (h.2.1 _ hp hl).le

end EK.Tetrahedron

namespace EK.Transition
open Simplex
/-- Three signs for all real p > 2, including both kinds of equality at the switch. -/
theorem three_signs :
    ∃ q, Crossing 2 q ∧ Switch 4 q ∧ ∀ p, 2 < p → Classification 2 q p := by
  obtain ⟨q,hq,he⟩ := switch_small (n:=4) (by decide) (by decide)
  exact ⟨q,Tetrahedron.crossing he hq,he,fun _ hp => Tetrahedron.classify he hp⟩
end EK.Transition

namespace EK.Hilbert
open Transition Simplex

theorem three_signs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin 3 → H} {p q : ℝ} (hq : Switch 4 q) (hp : 2 < p) (hv : unit v) :
    momentH v p ≤ Best 2 p ∧ (momentH v p = Best 2 p ↔ OnLine v ∧
      ((q ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ q ∧ IsPad (lengths v)))) :=
  odd_of_classification (by decide) hp (Tetrahedron.classify hq hp) hv

end EK.Hilbert
