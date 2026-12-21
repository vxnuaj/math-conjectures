import SelectedBoxes
import TableTransport
/-! The table transport with h+1 rows uses h labels. Its entropy cost
is thus h-1 binomial factors, independently of every cell interval. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
open Info
variable {h m : ℕ}

def treeLoss (h m : ℕ) := ((h - 2 : ℕ):ℝ) * log (Bits.factor m)

def treeFactor (h m : ℕ) := Bits.factor m ^ (h-2)

theorem treeExp (h m : ℕ) : exp (treeLoss h m) = treeFactor h m := by
  rw [treeLoss,treeFactor,exp_nat_mul,exp_log (Bits.factorPos _)]

theorem treeLe (h m : ℕ) (mp : 0 < m) :
    treeFactor h m ≤ (√(2*m))^(h-2) :=
  pow_le_pow_left₀ (Bits.factorPos m).le (Bits.factorBound mp) _

variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ} {f : α → β} {μ : β → ℝ}
  {X : α → Vec (h*m)} {l u : Vec (h*m)} {b : Vec (h+m)}

def fixes (B : Finset α) (f : α → β) (X : α → Vec (h*m)) :=
  ∀ x ∈ B, ∀ y ∈ B, f x = f y →
    marginMatrix h m *ᵥ X x = marginMatrix h m *ᵥ X y

namespace Selected
open Hierarchy

variable {W : α → Vec ((h+1)*m)} {a c : Vec ((h+1)*m)} {d : Vec (h+1+m)}

omit [DecidableEq β] in
theorem fixedRoot (e : fixes B f W) : determined B f (top ∘ W) := by
  intro x hx y hy k
  have h (x) : read (top (W x)) univ =
      ∑ i, sums (marginMatrix (h+1) m *ᵥ W x) i :=
    (sum_fiberwise univ (rows _ _) (top (W x))).symm.trans
      (sum_congr rfl fun i _ => upperRow (W x) i)
  rw [Function.comp_apply,Function.comp_apply,h,h,e x hx y hy k]

omit [DecidableEq β] in
theorem separatesTop (e : fixes B f W) (inj : separates B f W) : separates B f (top ∘ W) := by
  intro x hx y hy k g
  apply inj x hx y hy k
  change top (W x) = top (W y) at g
  exact (fillTop (W x)).symm.trans (by rw [g,e x hx y hy k,fillTop])

theorem fromTree (hh : 0 < h) (mp : 0 < m) (e : fixes B f W)
    (inj : separates B f W) (hp : Block.Valid B p f μ)
    (hm : ∀ r, Block.Valid B r f μ → expected B r W ∈ boxFiber (marginMatrix (h+1) m) a c d) :
    Counting.transport B f W (fiber (marginMatrix (h+1) m) (Icc a c) d) p (treeLoss (h+1) m) := by
  obtain ⟨F,t,k⟩ := columnsIn hh mp
  let j : Fin h := ⟨0,hh⟩
  let C := fiber (marginMatrix (h+1) m) (Icc a c) d
  have a₁ (r) (hr : Block.Valid B r f μ) :
      quota (rows h m) (avg B r (top ∘ W)) (sums d) ∧
      covers C top (rows h m) (sums d) (avg B r (top ∘ W)) F :=
    ⟨quotas (hm r hr),coversFiber (hm r hr) t k⟩
  obtain ⟨q,hq,bnd,H⟩ := ordered (D := univ) (u := fun i x => W x i) (v := fun i y => y i)
    j (rowSize h m) t (fixedRoot e) (separatesTop e inj) hp a₁
    (fun r hr _ q i _ => cellNear (hm r hr) t k q i)
  refine ⟨q,hq,fun i => bnd i (mem_univ _),?_⟩
  rw [constLoss,Fintype.card_fin] at H
  simpa only [treeLoss,show h+1-2=h-1 by omega,Block.cond,C] using H

end Selected
end Mass.Tables
