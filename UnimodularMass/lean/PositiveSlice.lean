import RootProducts
import ScalarCapacity
noncomputable section
open Finset Polynomial
open scoped Polynomial ComplexConjugate
namespace Mass.Stable
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  {S : Finset α} {D : α → ι → ℕ} {w : α → ℝ} {z : ι → ℝ} {h N : ℕ}

theorem rotate {x : ℂ} (hx : 0 < x.im) : ∃ a : ℂ, 0 < a.im ∧ 0 < (a*x).im := by
  let t := x.im/(1+|x.re|)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨⟨1,t⟩,ht,?_⟩
  change 0 < 1*x.im + t*x.re
  have e : t*(1+|x.re|) = x.im := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg ht.le (show 0 ≤ |x.re|+x.re from neg_le_iff_add_nonneg.mp
    (neg_le_abs _))]

theorem posSlice (ht : total S D h) (hs : stable S D w)
    (hz : ∀ i, 0 < z i) (j : ι) (x : ℂ) (hx : 0 < x.im) :
    (uni S D (fun a => (w a : ℂ)) (fun i => (z i : ℂ)) j).eval x ≠ 0 := by
  obtain ⟨a,ha,hax⟩ := rotate hx
  let v := Function.update (fun i => (z i : ℂ)) j x
  have hu : upper fun i => a*v i := by
    intro i
    by_cases e : i = j
    · subst i; simpa [v] using hax
    · simpa [v,e,Complex.mul_im] using mul_pos ha (hz i)
  rw [evalUni]
  intro hz'
  apply hs _ hu
  rw [formHomog ht]
  exact mul_eq_zero_of_right _ hz'

theorem capacityAt (ht : total S D h) (hs : stable S D w)
    (ne : S.Nonempty) (hw : ∀ x ∈ S, 0 < w x) (hz : ∀ i, 0 < z i)
    (j : ι) {k : ℕ} {L : ℝ} (hl : 0 < L)
    (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ (uni S D w z j).eval x)
    (hn : 0 < N) (hd : ∀ x ∈ S, ∀ i, D x i ≤ N) :
    L ≤ √(2*N) * (uni S D w z j).coeff k := by
  let u := fun a => (w a : ℂ)
  let v := fun i => (z i : ℂ)
  let Q := uni S D u v j
  have pos : ∀ x : ℝ, 0 < x → 0 < (uni S D w z j).eval x := by
    intro x hx
    rw [evalUni]
    apply formPos ne hw
    intro i
    by_cases e : i = j
    · subst i; simpa using hx
    · simpa [e] using hz i
  have real (x : ℝ) : Q.eval (x:ℂ) = Complex.ofReal ((uni S D w z j).eval x) := by
    simp [Q,u,v,uni,rest,eval_finsetSum,eval_prod]
  have conjQ (x : ℂ) : Q.eval (conj x) = conj (Q.eval x) := by
    simp [Q,u,v,uni,rest,eval_finsetSum,eval_prod]
  obtain ⟨r,c,hr,eq⟩ := factorReal pos real conjQ (posSlice ht hs hz j)
  apply Bits.scalarCapacity hr eq hl cap hn
  rw [Fintype.card_fin]
  exact degreeUni hd u v j
end Mass.Stable
