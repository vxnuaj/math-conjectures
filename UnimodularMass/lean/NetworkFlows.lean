import NetworkModel
/-! Signed flows, allowing loops and parallel edges. The cost depends on
the numbers of chords assigned to each recipient, with one label free. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]
namespace Graph
variable (G : Graph v c K) {x : Vec (v+c)} {y z : Fin c ⊕ K → ℤ}

def factor (j : K) := ∏ i ∈ univ.erase j, Bits.factor (G.degree i)

theorem factorUpper (j : K) {D : ℕ} (h : ∀ i, i ≠ j → G.degree i ≤ D) :
    G.factor j ≤ (√(2*D)) ^ (Fintype.card K - 1) := by
  calc
    _ ≤ ∏ _i ∈ univ.erase j, √(2*D) := by
      apply prod_le_prod (fun i _ => (Bits.factorPos _).le)
      intro i hi
      refine (Bits.factorBound (show 0 < G.degree i from Nat.succ_pos _)).trans ?_
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (h i (mem_erase.mp hi).1)) (by norm_num))
    _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ j),card_univ]

variable (j : K) {J : Fin (v+c) → Set ℤ} {p : Vec (v+c) → ℝ} {b : Vec v}

theorem balance {l u : Vec (v+c)} (hp : OnSet (Icc l u) p)
    (hm : meanOutput G.matrix (Icc l u) p b) :
    balanceAt G.matrix (Icc l u) b p (loss G.degree j) := by
  letI : Nonempty K := ⟨j⟩
  exact G.model.balance j G.sized hp hm

theorem integrable (box : ∀ i, (J i).OrdConnected)
    (hp : Discrete.First p) (hs : Discrete.inBox p J)
    (hm : liftA G.matrix *ᵥ Discrete.avg p = liftV b) :
    Discrete.balanced G.matrix J b p (loss G.degree j) := by
  letI : Nonempty K := ⟨j⟩
  exact G.model.integrable j G.sized box hp hs hm

open Counting
theorem series (box : ∀ i, (J i).OrdConnected)
    {w : Fin (v+c) → ℤ → ℝ} (s : ∀ i l u, Set.Icc l u ⊆ J i → Site (w i) l u)
    (q : Vec v → ℝ) (pos : ∀ y, 0 ≤ q y) (norm : HasSum q 1)
    (b : Vec v) (mean : ∀ i, HasSum (fun y => (y i:ℝ)*q y) (b i:ℝ))
    (ne : ∀ y, 0 < q y → (points G.matrix J y).Nonempty ∧ Summable (Counting.term G.matrix J w y)) :
    ∃ Z : Vec v → ℝ, (∀ y, HasSum (Counting.term G.matrix J w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * q y) 0) ∧
      ∀ r, HasSum (fun y => log (Z y)*q y) r → exp r ≤ G.factor j * Z b := by
  letI : Nonempty K := ⟨j⟩
  exact G.model.series j G.sized box s q pos norm b mean ne

end Graph
end Mass.Network
