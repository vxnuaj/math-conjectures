/- Matching upper bound on the seven-destination graph. -/
import Msverify.Counterexample.Seven
namespace Msverify.Seven

def way : Fin 7 → List Arc := ![
  [74,73,72,71,68,56,54,48,36,19,18,9,0],
  [74,66,64,57,51,50,47,44,39,38,24,17,6,1],
  [69,63,45,42,34,33,32,29,12,10,2],
  [74,73,72,71,68,67,64,57,51,50,47,44,39,38,37,19,18,15,14,4,3],
  [144,138,137,130,129,128,116,105,102,101,97,96,95,93,84,83,82,76],
  [149,148,147,146,143,142,139,132,126,125,122,121,117,109,108,107,104,87,85,77],
  [149,141,139,132,126,125,122,119,114,113,112,94,93,90,89,79,78]]

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem hh : ∀ j, way j ≠ [] := by decide +kernel

def witness (i : Fin 7) : DirectedPath tail head source (sink i) := by
  have h₁ : ∀ j, (way j).Nodup := by decide +kernel
  have h₂ : ∀ j, tail ((way j).head (hh j)) = source := by decide +kernel
  have h₃ : ∀ j, head ((way j).getLast (hh j)) = sink j := by decide +kernel
  have h₄ : ∀ j, (way j).IsChain (fun a b => head a = tail b) := by decide +kernel
  have h₅ : ∀ j, (source :: (way j).map head).Nodup := by decide +kernel
  exact ⟨way i,hh i,h₁ i,h₂ i,h₃ i,h₄ i,h₅ i⟩

theorem attain (e : Arc) : |routingLoad tail head demand witness e - x e| ≤ 93 := by
  have check : ∀ a, y witness a ≤ ref a + 93 ∧ ref a ≤ y witness a + 93 := by decide +kernel
  rw [cast_y,x,abs_le]
  have h : (y witness e : ℝ) ≤ ref e + (93:ℝ) := by exact_mod_cast (check e).1
  have h' : (ref e : ℝ) ≤ y witness e + (93:ℝ) := by exact_mod_cast (check e).2
  constructor <;> linarith

theorem exact_error :
    (∀ p : Routes, ∃ e, 93 ≤ |routingLoad tail head demand p e - x e|) ∧
    (∃ p : Routes, ∀ e, |routingLoad tail head demand p e - x e| ≤ 93) :=
  ⟨discrepancy,witness,attain⟩

end Msverify.Seven
