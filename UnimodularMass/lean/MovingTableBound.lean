import ThinModel
/-! Package both assertions for use at all table shapes, with or
without extra weights on the distances to the endpoints. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}

structure Guarantee (A : Mat r n) (L F : ℝ) : Prop where
  entropy : ∀ {J : Fin n → Set ℤ} {d : Vec (width r n)} {p : Vec (width n n) → ℝ},
    (∀ i, (J i).OrdConnected) → Discrete.First p → Discrete.inBox p (intervals J) →
    liftA (matrix A) *ᵥ Discrete.avg p = liftV d →
    Discrete.balanced (matrix A) (intervals J) d p L
  series : ∀ {J : Fin n → Set ℤ} {w f g : Fin n → ℤ → ℝ} {d : Vec (width r n)},
    (∀ i, (J i).OrdConnected) → (∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u) →
    slackSite f → slackSite g → ∀ p : Vec (width r n) → ℝ, (∀ y, 0 ≤ p y) → HasSum p 1 →
    (∀ i, HasSum (fun y => (y i:ℝ)*p y) (d i:ℝ)) → (∀ y, 0 < p y → (allowed A J y).Nonempty) →
    0 < partition A J w f g d ∧
    Summable (fun y => max (log (partition A J w f g y) * p y) 0) ∧
    ∀ v, HasSum (fun y => log (partition A J w f g y)*p y) v →
      exp v ≤ F * partition A J w f g d

variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
  {tag : I → K}

theorem guarantee [Nonempty I] (M : Model A tag) (j : K) {N : K → ℕ} (hn : sized tag N) :
    Guarantee A (loss N j) (exp (loss N j)) := by
  refine ⟨fun box hp hs hm => entropy M j hn box hp hs hm,?_⟩
  simp only [loss,exp_sum,exp_log (Bits.factorPos _)]
  exact fun box a b c => series M j hn box a b c

end Mass.Moving

namespace Mass.Tables
open Laminar Hierarchy

theorem moving (h m : ℕ) :
    Moving.Guarantee (marginMatrix h m) (treeLoss h m) (treeFactor h m) := by
  rw [← treeExp]
  by_cases e : h ≤ 1 ∨ m = 0
  · have a : sized (id : Unit → Unit) (fun _ => 1) := by
      intro k; simp [byLabel]
    have b := Moving.guarantee (thinModel e) () a
    rw [(treeExact (h := h) (m := m) (by omega)).1]
    simpa only [constLoss,Fintype.card_unit,Nat.sub_self,Nat.cast_zero,zero_mul] using b
  cases h with
  | zero => omega
  | succ h =>
    have hh : 0 < h := by omega
    have mp : 0 < m := by omega
    let i : Fin h := ⟨0,hh⟩
    let j : Fin m := ⟨0,mp⟩
    letI : Nonempty (Selected.Index h m) := ⟨(i,j)⟩
    simpa only [treeLoss,show h+1-2=h-1 by omega,constLoss,Fintype.card_fin] using
      Moving.guarantee (Selected.model j) i (Selected.rowSize h m)

end Mass.Tables
