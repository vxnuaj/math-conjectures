import Dimension
noncomputable section
open Finset Real Matrix
namespace Mass

/-- Extend a positive log-concave sequence on any finite interval, including
a singleton, by taking the maximum of its negative log secants. -/
theorem Site.extend {a b : ℤ} {w : ℤ → ℝ} (s : Site w a b) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ∀ k, a ≤ k → k ≤ b → f k = -log (w k) := by
  by_cases lt : a < b
  · let S := Ico a b
    have ne : S.Nonempty := ⟨a,mem_Ico.mpr ⟨le_rfl,lt⟩⟩
    let L (x : ℝ) (i : ℤ) := -log (w i) - (x-i)*(log (w (i+1))-log (w i))
    let f (x : ℝ) := S.sup' ne (L x)
    refine ⟨f,⟨convex_univ,?_⟩,?_⟩
    · intro x _ y _ c d hc hd e
      simp only [smul_eq_mul]
      refine sup'_le ne _ fun i hi => ?_
      calc
        _ = c * L x i + d * L y i := by unfold L; rw [show d = 1-c by linarith]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_sup' (L x) hi) hc)
          (mul_le_mul_of_nonneg_left (le_sup' (L y) hi) hd)
    intro k hk sk
    apply le_antisymm
    · apply sup'_le
      intro i hi
      unfold L
      linarith [s.secant (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 hk sk]
    rcases sk.eq_or_lt with rfl|less
    · apply le_sup'_of_le (L k) (b := k-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
      unfold L
      rw [sub_add_cancel]
      push_cast
      exact le_of_eq (by ring)
    exact le_sup'_of_le (L k) (mem_Ico.mpr ⟨hk,less⟩) (by simp [L])
  refine ⟨fun _ => -log (w a),convexOn_const _ convex_univ,?_⟩
  intro k ha hb
  rw [show k = a by omega]

namespace Dual
variable {n : ℕ} {w : Fin n → ℤ → ℝ} {l u : Vec n}

theorem extend (s : ∀ i, Site (w i) (l i) (u i)) :
    ∃ g ∈ cone n, ∀ x ∈ Icc l u, wt w x = exp (-V g x) := by
  choose g c e using fun i => (s i).extend
  refine ⟨g,c,fun x hx => ?_⟩
  rw [← productSite,wt,wt]
  apply prod_congr rfl
  intro i _
  obtain ⟨hi,hu⟩ := mem_Icc.mp hx
  rw [site,e i _ (hi i) (hu i),neg_neg,exp_log ((s i).pos _ (hi i) (hu i))]

end Dual
end Mass
