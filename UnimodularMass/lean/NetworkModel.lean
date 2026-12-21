import NetworkTotals
/-! Explicit section and kernel model for the reduced incidence matrix. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]
namespace Graph
variable (G : Graph v c K) {x : Vec (v+c)} {y z : Fin c ⊕ K → ℤ}

def back : Mat (v+c) v := Matrix.of (Fin.addCases G.tree.cuts (fun _ _ => 0))

omit [DecidableEq K] in
theorem chordOf (y : Fin c ⊕ K → ℤ) (a : Fin c) :
    chord (moves G.sets (negative v c) y) a = y (Sum.inl a) := by
  simp [chord,moves,sets,negative,orient,Hierarchy.read]

omit [DecidableEq K] in
theorem treeOf (y : Fin c ⊕ K → ℤ) (i : Fin v) :
    moves G.sets (negative v c) y (Fin.castAdd c i) = -Hierarchy.read y (G.branches i) := by
  simp [moves,sets,negative,orient]

theorem vanishes (hy : neutral G.tag y) : G.matrix *ᵥ moves G.sets (negative v c) y = 0 := by
  apply G.tree.detects
  funext i
  rw [G.cutEquation,G.treeOf,G.subtotal hy]
  simp only [G.chordOf,neg_add_cancel,Pi.zero_apply]

theorem decodeWord (x : Vec (v+c)) :
    x = G.back *ᵥ (G.matrix *ᵥ x) + moves G.sets (negative v c) (G.word x) := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    have e : (G.back *ᵥ (G.matrix *ᵥ x)) (Fin.castAdd c i) =
        (G.tree.cuts *ᵥ (G.matrix *ᵥ x)) i := by
      simp [back,mulVec,dotProduct]
    rw [Pi.add_apply,e,G.cutEquation,G.treeOf,G.subtotal (G.law x)]
    exact (add_neg_cancel_right _ _).symm
  | right a =>
    have e : (G.back *ᵥ (G.matrix *ᵥ x)) (Fin.natAdd v a) = 0 := by
      simp [back,mulVec,dotProduct]
    rw [Pi.add_apply,e,zero_add]
    exact (G.chordOf (G.word x) a).symm

def model : Model G.matrix G.tag where
  back := G.back
  sets := G.sets
  flip := negative v c
  lam := G.nestedSets
  inner _ hy := G.vanishes hy
  inj y hy z hz e := G.unique hy hz fun a => by rw [← G.chordOf y a,e,G.chordOf]
  full x := ⟨G.word x,G.law x,G.decodeWord x⟩

end Graph
end Mass.Network
