/- Positive controls for the two explicit eleven-slot words. -/
import Msverify.K3.Independent.ForcedSlot
import Msverify.K3.Independent.StrandLift

namespace Msverify.K3.Game.Back

open Network Forward

def slots (k : ℕ) : Fin 3 → Fin 11 :=
  fun i => ⟨((k / (16 ^ (2 - i.val))) % 16) % 11,by omega⟩

def distinct (f : Fin 3 → Fin 11) : Bool :=
  f 0 != f 1 && f 0 != f 2 && f 1 != f 2

def gateOK (e : ℕ) (f : Fin 3 → Fin 11) : Bool :=
  let w := (if e.testBit (f 0).val then 4 else 0) +
    (if e.testBit (f 1).val then 4 else 0) + (if e.testBit (f 2).val then 3 else 0)
  decide (w < size e 11 + 4 ∧ size e 11 < w + 4)

def walkOK (e : ℕ) (f g : Fin 3 → Fin 11) : Bool :=
  decide (∀ i, f i = g i ∨ e.testBit (f i).val = true ∧ e.testBit (g i).val = true)

def validate : List ℕ → List ℕ → ℕ → Bool
  | [], [], k => distinct (slots k)
  | e::L, j::l, k => distinct (slots k) && gateOK e (slots j) &&
      walkOK e (slots j) (slots k) && validate L l j
  | _, _, _ => false

theorem distinct_sound {f} (h : distinct f) : Safe d443 4 f := by
  simp [distinct] at h
  intro j
  simp [Fin.sum_univ_three,d443]
  split_ifs <;> norm_num
  all_goals grind

theorem gate_sound {e f} (h : gateOK e f) :
    |weight d443 (set 11 e) f - ((set 11 e).card : ℤ)| < (4 : ℤ) := by
  simp only [gateOK,decide_eq_true_eq] at h
  simp [weight,Fin.sum_univ_three,d443,mem_set,← size_eq,abs_lt]
  split_ifs at * <;> omega

theorem validate_sound (L l : List ℕ) (k : ℕ) (h : validate L l k) :
    Lines d443 4 (L.map (set 11)) (slots k) := by
  induction L generalizing l k with
  | nil =>
    cases l with
    | nil => exact initial (distinct_sound h)
    | cons => contradiction
  | cons e L ih =>
    cases l with
    | nil => contradiction
    | cons j l =>
      simp only [validate,Bool.and_eq_true] at h
      refine extend (ih l j h.2) (gate_sound h.1.1.2) ?_ (distinct_sound h.1.1.1)
      simpa [Exchange,mem_set] using (of_decide_eq_true h.1.2 :
        ∀ i, slots j i = slots k i ∨ e.testBit (slots j i).val = true ∧ e.testBit (slots k i).val = true)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def lightSteps : List ℕ := [
  0x07a, 0x07a, 0x07a, 0x67a, 0x67a, 0x27a, 0x27a, 0x27a,
  0x27a, 0x87a, 0x87a, 0x57a, 0x37a, 0x37a, 0x37a, 0x37a,
  0x87a, 0x87a, 0x47a, 0x47a, 0x47a, 0x4a7, 0x465, 0x465,
  0x465, 0x465, 0x465, 0x465, 0x465, 0x465, 0x465, 0x465,
  0x465, 0x465, 0x465, 0x465, 0x465, 0x465, 0x465, 0x465,
  0x465, 0x465, 0x465, 0x465, 0x465, 0x415, 0x415, 0x415,
  0x415, 0x415, 0x415, 0x415, 0x013, 0x013, 0x013, 0x013,
  0x013, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013]

theorem lightLines : Lines d443 4 (two.map (set 11)) (slots 0x04a) :=
  validate_sound two lightSteps _ (by decide +kernel)

def pairOneSteps : List ℕ := [
  0x6a1, 0x6a1, 0x6a1, 0x6a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1,
  0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x8a1,
  0x8a3, 0x8a3, 0x8a3, 0x8a3, 0x8a3, 0xa53, 0xa53, 0xa53,
  0xa83, 0x083, 0x083, 0x083, 0x083, 0x083, 0x083, 0x083,
  0x083, 0x783, 0x783, 0xa83, 0xa83, 0xa53, 0xa53, 0xa93,
  0xa93, 0xa63, 0xa63, 0xa63, 0xa13, 0xa13, 0xa13, 0xa13,
  0xa13, 0xa13, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013,
  0x013, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013]

theorem pairOneLines : Lines d443 4 (short.map (set 11)) (slots 0x4a1) :=
  validate_sound short pairOneSteps _ (by decide +kernel)

def pairEightSteps : List ℕ := [
  0x6a8, 0x6a1, 0x6a1, 0x6a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1,
  0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x3a1, 0x8a1,
  0x8a3, 0x8a3, 0x8a3, 0x8a3, 0x8a3, 0xa53, 0xa53, 0xa53,
  0xa83, 0x083, 0x083, 0x083, 0x083, 0x083, 0x083, 0x083,
  0x083, 0x783, 0x783, 0xa83, 0xa83, 0xa53, 0xa53, 0xa93,
  0xa93, 0xa63, 0xa63, 0xa63, 0xa13, 0xa13, 0xa13, 0xa13,
  0xa13, 0xa13, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013,
  0x013, 0x013, 0x013, 0x013, 0x013, 0x013, 0x013]

theorem pairEightLines : Lines d443 4 (short.map (set 11)) (slots 0x4a8) :=
  validate_sound short pairEightSteps _ (by decide +kernel)

end Msverify.K3.Game.Back
