/-! Integer certificates. All comparisons are reduced by the kernel. -/
namespace EK.Cert
def W : Nat := 1000000000
def logN (z : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => logN z n + (z^n*W)/((n+2)*W^n)
def tail (y : Nat) : Nat → Nat
 | 0 => 130000
 | k+1 => let t := (k+1)*3141590000
          tail y k + (2*t*y*W^3/((t^2-y^2)^2)+1)
def rad (x y : Nat) := W/24+1+(y^4/(40320*W^3)+1)-x^2/(720*W)
def low (y r : Nat) := W/2 - (y^2*r/W^2+1)
def zed (x p : Nat) := x^2*p/W^2
def curv (p z r : Nat) := p^2*(logN z 34)/W^2 - r
def central (y u : Nat) := u*W^3/(W^3+2*y^2*u)
def checkAt (i margin : Nat) : Bool :=
 let x := i*500000
 let y := (i+1)*500000
 let r := rad x y
 let p := low y r
 let z := zed x p
 let u := curv p z r
 let a := central y u
 let c := W-z
 decide (0 < p ∧ 0 < u ∧ z < W ∧
   10000*a + 679*W ≥ 10000*tail y 20+1253*c+165*(c^15/W^14+1)+margin)

-- The minimum scaled margin is attained in cell 2755.
def checkCell (i : Nat) := checkAt i 848644441
theorem tight : checkAt 2755 848644442 = false := by decide +kernel

def allCells (a : Nat) : Nat → Bool
 | 0 => true
 | n+1 => checkCell (a+n) && allCells a n
theorem extract {a i n : Nat} (h : allCells a n = true) (hi : a ≤ i) (hj : i < a+n) :
    checkCell i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allCells,Bool.and_eq_true] at h
    by_cases he : i = a+n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)
set_option maxHeartbeats 0
set_option maxRecDepth 4096
private theorem block0 : allCells 0 256 = true := by decide +kernel
private theorem block256 : allCells 256 256 = true := by decide +kernel
private theorem block512 : allCells 512 256 = true := by decide +kernel
private theorem block768 : allCells 768 256 = true := by decide +kernel
private theorem block1024 : allCells 1024 256 = true := by decide +kernel
private theorem block1280 : allCells 1280 256 = true := by decide +kernel
private theorem block1536 : allCells 1536 256 = true := by decide +kernel
private theorem block1792 : allCells 1792 256 = true := by decide +kernel
private theorem block2048 : allCells 2048 256 = true := by decide +kernel
private theorem block2304 : allCells 2304 256 = true := by decide +kernel
private theorem block2560 : allCells 2560 256 = true := by decide +kernel
private theorem block2816 : allCells 2816 256 = true := by decide +kernel
private theorem block3072 : allCells 3072 70 = true := by decide +kernel
theorem grid (i : Nat) (h : i < 3142) : checkCell i = true := by
  by_cases h0 : i < 256
  · exact extract block0 (by omega) h0
  by_cases h256 : i < 512
  · exact extract block256 (by omega) h256
  by_cases h512 : i < 768
  · exact extract block512 (by omega) h512
  by_cases h768 : i < 1024
  · exact extract block768 (by omega) h768
  by_cases h1024 : i < 1280
  · exact extract block1024 (by omega) h1024
  by_cases h1280 : i < 1536
  · exact extract block1280 (by omega) h1280
  by_cases h1536 : i < 1792
  · exact extract block1536 (by omega) h1536
  by_cases h1792 : i < 2048
  · exact extract block1792 (by omega) h1792
  by_cases h2048 : i < 2304
  · exact extract block2048 (by omega) h2048
  by_cases h2304 : i < 2560
  · exact extract block2304 (by omega) h2304
  by_cases h2560 : i < 2816
  · exact extract block2560 (by omega) h2560
  by_cases h2816 : i < 3072
  · exact extract block2816 (by omega) h2816
  exact extract block3072 (by omega) h
end EK.Cert
