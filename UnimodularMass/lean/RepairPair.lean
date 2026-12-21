import RepairMove
import RepairAbs
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
open Filter
open scoped Topology
variable [DecidableEq I] {X Y D : Board J I} {a b : I} {p s ε : ℝ}

def loss (t : I → ℝ) (X : Board J I) := ∑ i, |row X i - t i|

theorem moveDecrease (d : Path X Y a b D) (hp : 0 < p) (hs : 0 < s) (he : 0 < ε)
    (ne : a ≠ b) (t : I → ℝ) (ha : t a ≤ row X a-ε/p)
    (ha' : row Y a+ε/s ≤ t a) (hb : row X b + ε/p ≤ row Y b - ε/s) :
    p*loss t (move X D p ε) + s*loss t (move Y (-D) s ε) + 2*ε ≤
      p*loss t X + s*loss t Y := by
  have each (i : I) (_ : i ∈ univ) :
      p*|row (move X D p ε) i-t i| + s*|row (move Y (-D) s ε) i-t i| +
        (if i = a then 2*ε else 0) ≤ p*|row X i-t i| + s*|row Y i-t i| := by
    rw [moveRow d,moveRow d.rev]
    by_cases e : i = a
    · subst i
      simpa [jump,ne,sub_eq_add_neg] using decrease hp hs ha ha'
    by_cases f : i = b
    · subst i
      simpa [jump,e,sub_eq_add_neg] using noIncrease hp hs he hb (t b)
    simp [jump,e,f]
  have eq := sum_le_sum each
  simpa only [loss,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] using eq

theorem pair (hp : 0 < p) (hs : 0 < s) (hx : X ∈ Set.Icc 0 1)
    (hy : Y ∈ Set.Icc 0 1) (same : ∀ j, col X j = col Y j)
    (t : I → ℝ) (ha : t a < row X a) (ha' : row Y a < t a)
    (A B : Board J I) :
    ∃ ε > 0, ∃ U ∈ Set.Icc (0 : Board J I) 1, ∃ V ∈ Set.Icc (0 : Board J I) 1,
      (∀ j, col U j = col X j) ∧ (∀ j, col V j = col Y j) ∧
      (∀ j i, p * U j i + s * V j i = p * X j i + s * Y j i) ∧
      p*loss t U + s*loss t V + 2*ε ≤ p*loss t X + s*loss t Y ∧
      p*length (U-A) + s*length (V-B) ≤ p*length (X-A) + s*length (Y-B) + scale I * (2*ε) := by
  obtain ⟨b,lt,D,d,le⟩ := path same (ha'.trans ha)
  have ne : a ≠ b := by intro e; subst b; linarith
  have one : ∀ᶠ ε in 𝓝 (0:ℝ), t a < row X a - ε/p :=
    ContinuousAt.eventually_lt continuousAt_const
      (f := fun _ => t a) (g := fun ε => row X a - ε/p) (by fun_prop) (by simpa using ha)
  have two : ∀ᶠ ε in 𝓝 (0:ℝ), row Y a + ε/s < t a :=
    ContinuousAt.eventually_lt (f := fun ε => row Y a + ε/s)
      (g := fun _ => t a) (by fun_prop) continuousAt_const (by simpa using ha')
  have three : ∀ᶠ ε in 𝓝 (0:ℝ), row X b + ε/p < row Y b - ε/s :=
    ContinuousAt.eventually_lt (f := fun ε => row X b + ε/p)
      (g := fun ε => row Y b - ε/s) (by fun_prop) (by fun_prop) (by simpa using lt)
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,ux,vy,h₁,h₂,h₃⟩ := (pos.and ((smallStep d hp hx hy).and
    ((smallStep d.rev hs hy hx).and ((one.and (two.and three)).filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨ε,he,_,ux,_,vy,moveCol d _ _,moveCol d.rev _ _,conservation _ _ _ hp hs ε,
    moveDecrease d hp hs he ne t h₁.le h₂.le h₃.le,?_⟩
  have right := moveCost Y (-D) B hs he
  rw [lengthNeg] at right
  linarith only [right,moveCost X D A hp he,mul_le_mul_of_nonneg_left le he.le]
end Mass.Repair
