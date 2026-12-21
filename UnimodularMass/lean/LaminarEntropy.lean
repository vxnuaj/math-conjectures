import LaminarEdges
/-! Conditional entropy and weighted counting for laminar kernel models. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Laminar
open Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
variable {tag : I → K} {x : Vec n} {b : Vec r} {y : I → ℤ}
open Info
variable {B : Finset (Vec n)} {p : Vec n → ℝ}

namespace Model
variable [Nonempty I] (M : Model A tag) {N : K → ℕ} (j : K)
    (hn : sized tag N) {l u : Vec n}
include M hn

theorem balance (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b) :
    balanceAt A (Icc l u) b p (loss N j) := by
  obtain ⟨F,t,sub⟩ := refinement M.lam
  let C := fiber A (Icc l u) b
  let μ := push (Icc l u) p A.mulVec
  have h : Block.Valid (Icc l u) p A.mulVec μ := ⟨hp,rfl⟩
  have r : determined (Icc l u) A.mulVec M.word :=
    fun x _ y _ _ => (M.entire x).trans (M.entire y).symm
  obtain ⟨Q,hQ,c,e⟩ := ordered (C := C) (Y := M.word) (d := 0) (D := univ)
    (u := fun i x => x i) (v := fun i x => x i) j hn t r (M.separatesOn _) h
    (fun q hq => ⟨M.quotas _ q,M.allWords hq.law (sameMean hm hq.demand) sub⟩)
    (fun q hq _ m i _ => M.edges (sameMean hm hq.demand) sub m i)
  exact Tables.fromTransport ⟨Q,hQ,fun i => c i (mem_univ _),e⟩

variable {J : Fin n → Set ℤ}

theorem integrable (box : ∀ i, (J i).OrdConnected)
    (hp : Discrete.First p) (hs : Discrete.inBox p J) (hm : liftA A *ᵥ Discrete.avg p = liftV b) :
    Discrete.balanced A J b p (loss N j) :=
  Discrete.fromUniform (fun _ _ _ _ => M.balance j hn) box hp hs hm

open Counting
theorem series (box : ∀ i, (J i).OrdConnected)
    {w : Fin n → ℤ → ℝ} (s : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u)
    (q : Vec r → ℝ) (pos : ∀ y, 0 ≤ q y) (norm : HasSum q 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*q y) (b j:ℝ))
    (ne : ∀ y, 0 < q y → (points A J y).Nonempty ∧ Summable (Counting.term A J w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (Counting.term A J w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * q y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*q y) v →
        exp v ≤ (∏ i ∈ univ.erase j, Bits.factor (N i)) * Z b := by
  have a := intervalOfBalance box s q pos norm b mean (fun _ _ _ _ => M.balance j hn) ne
  simpa only [loss,exp_sum,exp_log (Bits.factorPos _)] using a

end Model
end Mass.Laminar
