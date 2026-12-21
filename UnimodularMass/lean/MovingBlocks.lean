import LaminarEntropy
/-! Three blocks for a value and its lower and upper slack. The same
packing on the demand side records the original demand and endpoints. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}

abbrev width (r n : ℕ) := r+(n+n)

def pack {α : Type} (x : Fin r → α) (s t : Fin n → α) : Fin (width r n) → α :=
  Fin.addCases x (Fin.addCases s t)

def val {α : Type} (x : Fin (width r n) → α) (i : Fin r) := x (Fin.castAdd (n+n) i)
def low {α : Type} (x : Fin (width r n) → α) (i : Fin n) := x (Fin.natAdd r (Fin.castAdd n i))
def high {α : Type} (x : Fin (width r n) → α) (i : Fin n) := x (Fin.natAdd r (Fin.natAdd n i))

variable {α : Type}

theorem valPack (x : Fin r → α) (s t : Fin n → α) : val (pack x s t) = x := by
  ext i
  simp [val,pack]

theorem lowPack (x : Fin r → α) (s t : Fin n → α) : low (pack x s t) = s := by
  ext i
  simp [low,pack]

theorem highPack (x : Fin r → α) (s t : Fin n → α) : high (pack x s t) = t := by
  ext i
  simp only [high,pack,Fin.addCases_right]

theorem packExt {x y : Fin (width r n) → α} (a : val x = val y)
    (b : low x = low y) (c : high x = high y) : x = y := by
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun a i
  | right i =>
    cases i using Fin.addCases with
    | left i => exact congrFun b i
    | right i => exact congrFun c i

theorem repack (x : Fin (width r n) → α) : pack (val x) (low x) (high x) = x :=
  packExt (valPack _ _ _) (lowPack _ _ _) (highPack _ _ _)

theorem packAdd (x y : Vec r) (a b c d : Vec n) :
    pack x a b + pack y c d = pack (x+y) (a+c) (b+d) := by
  apply packExt
  · change val (pack x a b) + val (pack y c d) = _
    rw [valPack,valPack,valPack]
  · change low (pack x a b) + low (pack y c d) = _
    rw [lowPack,lowPack,lowPack]
  · change high (pack x a b) + high (pack y c d) = _
    rw [highPack,highPack,highPack]

theorem packZero : pack (0 : Vec r) (0 : Vec n) 0 = 0 :=
  packExt (valPack _ _ _) (lowPack _ _ _) (highPack _ _ _)

def asMatrix {m k : ℕ} (f : Vec m → Vec k)
    (h : ∀ x y, f (x+y) = f x + f y) : Mat k m :=
  LinearMap.toMatrix' (AddMonoidHom.toIntLinearMap
    { toFun := f
      map_zero' := by
        have e := h 0 0
        rw [zero_add] at e
        exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← e,add_zero])
      map_add' := h })

theorem asMatrixApply {m k : ℕ} (f : Vec m → Vec k) (h : ∀ x y, f (x+y) = f x + f y)
    (x : Vec m) : asMatrix f h *ᵥ x = f x :=
  LinearMap.toMatrix'_mulVec _ _

end Mass.Moving
