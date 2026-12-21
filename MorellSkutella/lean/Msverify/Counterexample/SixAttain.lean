/- Matching upper bound on the six-destination graph. -/
import Msverify.Counterexample.Six
namespace Msverify.Six

def way : Fin 6 → List Arc := ![
  [248,240,239,227],
  [83,80,72,71,70,69,65,64,63,54,53,41,30,27,26,22,21,20,18,9,8,7,1],
  [226,225,224,223,220,219,210,207,203,202,199,198,194,186,185,184,183,179,178,174,171,170,165,164,161,160,156,148,147,146,145,141,140,136,133,132,127,126,123,122,118,110,109,108,107,103,102,98,95,94,89,88,85,82,77,76,75,58,55,51,50,47,46,42,34,33,32,29,12,10,2],
  [226,218,210,207,203,202,199,196,191,190,189,172,169,165,164,161,158,153,152,151,134,131,127,126,123,120,115,114,113,96,93,89,88,87,74,58,55,51,50,47,44,39,38,37,19,18,15,14,4,3],
  [246,234,228],
  [246,244,243,242,232,230,229]]

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem hh : ∀ j, way j ≠ [] := by decide +kernel

def witness (i : Fin 6) : DirectedPath tail head source (sink i) := by
  have h₁ : ∀ j, (way j).Nodup := by decide +kernel
  have h₂ : ∀ j, tail ((way j).head (hh j)) = source := by decide +kernel
  have h₃ : ∀ j, head ((way j).getLast (hh j)) = sink j := by decide +kernel
  have h₄ : ∀ j, (way j).IsChain (fun a b => head a = tail b) := by decide +kernel
  have h₅ : ∀ j, (source :: (way j).map head).Nodup := by decide +kernel
  exact ⟨way i,hh i,h₁ i,h₂ i,h₃ i,h₄ i,h₅ i⟩

theorem attain (e : Arc) : |routingLoad tail head demand witness e - x e| ≤ 540 := by
  have check : ∀ a, y witness a ≤ ref a + 540 ∧ ref a ≤ y witness a + 540 := by decide +kernel
  rw [cast_y,x,abs_le]
  have h : (y witness e : ℝ) ≤ ref e + (540:ℝ) := by exact_mod_cast (check e).1
  have h' : (ref e : ℝ) ≤ y witness e + (540:ℝ) := by exact_mod_cast (check e).2
  constructor <;> linarith

theorem exact_error :
    (∀ p : Routes, ∃ e, 540 ≤ |routingLoad tail head demand p e - x e|) ∧
    (∃ p : Routes, ∀ e, |routingLoad tail head demand p e - x e| ≤ 540) :=
  ⟨discrepancy,witness,attain⟩

end Msverify.Six
