import MovingProjection
import NetworkFlows
/-! Final moving-interval results with explicit table and graph constants. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
open Moving Hierarchy
namespace Tables
variable {h m : ℕ}

variable {J : Fin (h*m) → Set ℤ} {d : Vec (Moving.width (h+m) (h*m))}

theorem movingEntropy (box : ∀ i, (J i).OrdConnected)
    {p : Vec (Moving.width (h*m) (h*m)) → ℝ} (hp : Discrete.First p)
    (hs : Discrete.inBox p (intervals J))
    (hm : liftA (Moving.matrix (marginMatrix h m)) *ᵥ Discrete.avg p = liftV d) :
    Moving.witness (marginMatrix h m) J d p (treeLoss h m) :=
  (moving h m).output box hp hs hm

theorem movingCount (box : ∀ i, (J i).OrdConnected)
    {w f g : Fin (h*m) → ℤ → ℝ}
    (a : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u) (sf : slackSite f) (sg : slackSite g)
    (p : Vec (Moving.width (h+m) (h*m)) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (hm : ∀ i, HasSum (fun y => (y i:ℝ)*p y) (d i:ℝ))
    (ne : ∀ y, 0 < p y → (allowed (marginMatrix h m) J y).Nonempty) :
    0 < Moving.partition (marginMatrix h m) J w f g d ∧
    Summable (fun y => max (log (Moving.partition (marginMatrix h m) J w f g y) * p y) 0) ∧
    ∀ v', HasSum (fun y => log (Moving.partition (marginMatrix h m) J w f g y)*p y) v' →
      exp v' ≤ treeFactor h m * Moving.partition (marginMatrix h m) J w f g d :=
  (moving h m).series box a sf sg p pos norm hm ne

end Tables

namespace Network.Graph
variable {v c : ℕ} {K : Type} [Fintype K] [DecidableEq K]
  (G : Graph v c K) (j : K)

theorem moving : Guarantee G.matrix (loss G.degree j) (G.factor j) := by
  letI : Nonempty K := ⟨j⟩
  simpa only [factor,loss,exp_sum,exp_log (Bits.factorPos _)] using
    guarantee G.model j G.sized

variable {J : Fin (v+c) → Set ℤ} {d : Vec (Moving.width v (v+c))}

theorem movingEntropy (box : ∀ i, (J i).OrdConnected)
    {p : Vec (Moving.width (v+c) (v+c)) → ℝ} (hp : Discrete.First p)
    (hs : Discrete.inBox p (intervals J))
    (hm : liftA (Moving.matrix G.matrix) *ᵥ Discrete.avg p = liftV d) :
    Moving.witness G.matrix J d p (loss G.degree j) :=
  (G.moving j).output box hp hs hm

theorem movingCount (box : ∀ i, (J i).OrdConnected)
    {w f g : Fin (v+c) → ℤ → ℝ}
    (a : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u) (sf : slackSite f) (sg : slackSite g)
    (p : Vec (Moving.width v (v+c)) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (hm : ∀ i, HasSum (fun y => (y i:ℝ)*p y) (d i:ℝ))
    (ne : ∀ y, 0 < p y → (allowed G.matrix J y).Nonempty) :
    0 < Moving.partition G.matrix J w f g d ∧
    Summable (fun y => max (log (Moving.partition G.matrix J w f g y) * p y) 0) ∧
    ∀ v', HasSum (fun y => log (Moving.partition G.matrix J w f g y)*p y) v' →
      exp v' ≤ G.factor j * Moving.partition G.matrix J w f g d :=
  (G.moving j).series box a sf sg p pos norm hm ne

end Network.Graph
end Mass
