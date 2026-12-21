import MovingWeights
/-! Countably supported law of margins and endpoints. Slacks may have
their own positive log-concave weights. No integrability of energy is
assumed. The same constant works on every finite truncation. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}
open Counting
variable {J : Fin n → Set ℤ} {d : Vec (width r n)} {w f g : Fin n → ℤ → ℝ}

theorem boxes (box : ∀ i, (J i).OrdConnected) :
    ∀ i, (intervals J i).OrdConnected := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [intervals,pack,Fin.addCases_left] using box i
  | right i =>
    cases i using Fin.addCases <;>
      simp only [intervals,pack,Fin.addCases_left,Fin.addCases_right] <;> infer_instance

def slackSite (w : Fin n → ℤ → ℝ) :=
  ∀ i l u, Set.Icc l u ⊆ Set.Ici (0:ℤ) → Site (w i) l u

theorem one : slackSite (fun _ : Fin n => fun _ => 1) := by
  intro i l u _
  exact ⟨fun _ _ _ => one_pos,fun _ _ _ => by simp⟩

theorem sites (a : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u)
    (b : slackSite f) (c : slackSite g) :
    ∀ i l u, Set.Icc l u ⊆ intervals J i → Site (pack w f g i) l u := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [intervals,pack,Fin.addCases_left] using a i
  | right i =>
    cases i using Fin.addCases with
    | left i => simpa only [intervals,pack,Fin.addCases_right,Fin.addCases_left] using b i
    | right i => simpa only [intervals,pack,Fin.addCases_right] using c i

variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
  {tag : I → K}

variable [Nonempty I] (M : Model A tag) (j : K) {N : K → ℕ} (hn : sized tag N)
include M hn

theorem entropy (box : ∀ i, (J i).OrdConnected)
    {p : Vec (width n n) → ℝ} (hp : Discrete.First p) (hs : Discrete.inBox p (intervals J))
    (hm : liftA (matrix A) *ᵥ Discrete.avg p = liftV d) :
    Discrete.balanced (matrix A) (intervals J) d p (loss N j) :=
  (extend M).integrable j hn (boxes box) hp hs hm

theorem series (box : ∀ i, (J i).OrdConnected)
    (a : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u) (b : slackSite f) (c : slackSite g)
    (p : Vec (width r n) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (hm : ∀ i, HasSum (fun y => (y i:ℝ)*p y) (d i:ℝ))
    (ne : ∀ y, 0 < p y → (allowed A J y).Nonempty) :
    0 < partition A J w f g d ∧
      Summable (fun y => max (log (partition A J w f g y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (partition A J w f g y)*p y) v →
        exp v ≤ (∏ i ∈ univ.erase j, Bits.factor (N i)) * partition A J w f g d := by
  obtain ⟨Z,k,h⟩ := (extend M).series j hn (boxes box) (sites a b c) p pos norm d hm
    (fun y hy => by
      obtain ⟨x,hx⟩ := ne y hy
      exact ⟨⟨_,lifted hx⟩,(total _ _ _ _ _ _).summable⟩)
  have e : Z = partition A J w f g := funext fun y => (k y).unique (total _ _ _ _ _ _)
  exact e ▸ h

end Mass.Moving
