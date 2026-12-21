import Covering.ProfileTable

/-! Explicit edge sets, partitions and exact integer fiber tables. -/
namespace Covers.Product
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace Pendant

def G : Fin 4 → Finset (Fin 4) :=
  ![{0,1},{0,2},{1,2},{0,3}]
def a : Fin 4 → Fin 4 := ![0,1,2,1]
def b : Fin 4 → Fin 4 := ![0,1,2,2]

theorem simple : (∀ j, (G j).card = 2) ∧ Function.Injective G := by
  unfold Function.Injective
  decide +kernel

theorem reduction : two G a b := by
  apply two_of_pairs G a b 3 2 <;> decide +kernel

theorem first : table G a = [2,1,1,2] := by decide +kernel

theorem second : table G b = [1,2,1,2] := by decide +kernel

end Pendant

namespace Mixing

def G : Fin 8 → Finset (Fin 7) :=
  ![{0,5,3},{2,5,4},{0,6,4},{1,6,3},{1,6,4},{2,6,3},{1,2,5},{0,5,6}]
def a : Fin 7 → Fin 7 := ![1,1,2,3,3,4,5]
def b : Fin 7 → Fin 7 := ![2,1,2,3,3,4,5]

theorem simple : (∀ j, (G j).card = 3) ∧ Function.Injective G := by
  unfold Function.Injective
  decide +kernel

theorem reduction : two G a b := by
  apply two_of_pairs G a b 0 2 <;> decide +kernel

theorem first : table G a = [1,1,3,3,3,1,1,1] := by decide +kernel

theorem second : table G b = [2,2,2,2,2,2,1,1] := by decide +kernel

end Mixing

namespace Tie

def G : Fin 16 → Finset (Fin 9) :=
  ![{0,3,5},{0,4,7},{1,4,6},{1,3,8},{0,5,7},{0,6,8},{2,5,8},{2,6,7},{3,6,7},{4,5,8},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,2,8}]
def a : Fin 9 → Fin 9 := ![1,1,2,3,3,4,4,5,5]
def b : Fin 9 → Fin 9 := ![2,1,2,3,3,4,4,5,5]

theorem simple : (∀ j, (G j).card = 3) ∧ Function.Injective G := by
  unfold Function.Injective
  decide +kernel

theorem reduction : two G a b := by
  apply two_of_pairs G a b 0 2 <;> decide +kernel

theorem first : table G a = [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] := by decide +kernel

theorem second : table G b = [1,1,1,1,4,4,4,4,2,2,2,2,2,2,2,2] := by decide +kernel

end Tie

namespace Positive

def G : Fin 17 → Finset (Fin 9) :=
  ![{0,3,5},{0,4,7},{1,4,6},{1,3,8},{0,5,7},{0,6,8},{2,5,8},{2,6,7},{3,6,7},{4,5,8},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,2,8},{3,5,7}]
def a : Fin 9 → Fin 9 := ![1,1,2,3,3,4,4,5,5]
def b : Fin 9 → Fin 9 := ![2,1,2,3,3,4,4,5,5]

theorem simple : (∀ j, (G j).card = 3) ∧ Function.Injective G := by
  unfold Function.Injective
  decide +kernel

theorem reduction : two G a b := by
  apply two_of_pairs G a b 0 2 <;> decide +kernel

theorem first : table G a = [2,2,2,2,2,2,2,2,3,3,2,2,2,2,2,2,3] := by decide +kernel

theorem second : table G b = [1,1,1,1,4,4,4,4,3,3,2,2,2,2,2,2,3] := by decide +kernel

end Positive

namespace Switch

def G : Fin 20 → Finset (Fin 9) :=
  ![{0,3,5},{0,4,7},{1,4,6},{1,3,8},{0,5,7},{0,6,8},{2,5,8},{2,6,7},{3,6,7},{4,5,8},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,2,8},{0,5,8},{0,6,7},{2,5,7},{2,6,8}]
def a : Fin 9 → Fin 9 := ![1,1,2,3,3,4,4,5,5]
def b : Fin 9 → Fin 9 := ![2,1,2,3,3,4,4,5,5]

theorem simple : (∀ j, (G j).card = 3) ∧ Function.Injective G := by
  unfold Function.Injective
  decide +kernel

theorem reduction : two G a b := by
  apply two_of_pairs G a b 0 2 <;> decide +kernel

theorem first : table G a = [2,2,2,2,4,4,4,4,2,2,2,2,2,2,2,2,4,4,4,4] := by decide +kernel

theorem second : table G b = [1,1,1,1,8,8,8,8,2,2,2,2,2,2,2,2,8,8,8,8] := by decide +kernel

end Switch

end Covers.Product
