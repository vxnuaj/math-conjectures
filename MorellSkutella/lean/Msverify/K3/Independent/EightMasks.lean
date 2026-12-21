import Msverify.K3.Independent.EightSpec

namespace Msverify.K3.Eight.Check

abbrev Code := Fin 256

def event (e : Code) : Finset Slot :=
  Finset.univ.filter fun i => e.val.testBit i.val

theorem event_onto : Function.Surjective event := by
  apply (Fintype.bijective_iff_injective_and_card event).mpr
    ⟨?_, by simp [Code, Slot, Fintype.card_finset]⟩ |>.surjective
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have b : (⟨k,hk⟩ : Slot) ∈ event i ↔ (⟨k,hk⟩ : Slot) ∈ event j := by rw [h]
    simpa [event] using b
  · have hl : 256 ≤ 2 ^ k := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)
    exact (Nat.testBit_lt_two_pow (i.isLt.trans_le hl)).trans
      (Nat.testBit_lt_two_pow (j.isLt.trans_le hl)).symm

def column (i : Slot) : ℕ :=
  if i.val = 0 then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa else
  if i.val = 1 then 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc else
  if i.val = 2 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else
  if i.val = 3 then 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00 else
  if i.val = 4 then 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000 else
  if i.val = 5 then 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000 else
  if i.val = 6 then 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000 else
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000

def byLoad (w : ℕ) : ℕ :=
  if w = 0 then 0x100000001000101170000000100010117000101170117177f else
  if w = 2 then 0x101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff else
  if w = 3 then 0x117177f177f7fff177f7fff7fffffff177f7fff7fffffff7ffffffffffffffe else
  if w = 5 then 0x7ffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880 else
  if w = 6 then 0xfffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000 else
  0xfee8e880e8808000e880800080000000e8808000800000008000000000000000

def count (e : Code) : ℕ :=
  (if e.val.testBit 0 then 1 else 0) +
  (if e.val.testBit 1 then 1 else 0) +
  (if e.val.testBit 2 then 1 else 0) +
  (if e.val.testBit 3 then 1 else 0) +
  (if e.val.testBit 4 then 1 else 0) +
  (if e.val.testBit 5 then 1 else 0) +
  (if e.val.testBit 6 then 1 else 0) +
  (if e.val.testBit 7 then 1 else 0)

theorem count_eq (e : Code) : count e = (event e).card := by
  rw [event, Finset.card_filter]
  simp [-Finset.sum_boole, Slot, Fin.sum_univ_succ, count, add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem column_check : ∀ i : Slot, ∀ e : Code,
    (column i).testBit e.val = e.val.testBit i.val ∧ column i < 2^256 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem load_check : ∀ w : Fin 9, w.val ≠ 1 → w.val ≠ 4 → w.val ≠ 7 →
    ∀ e : Code, byLoad w.val < 2^256 ∧
    ((byLoad w.val).testBit e.val = true → |(w.val : ℤ) - (count e : ℤ)| < 3) := by
  decide +kernel


/-- Repeat a 256-bit event mask in consecutive blocks, low block first. -/
def repeatBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,x => x ||| (repeatBits n x <<< 256)

theorem at_repeat {x : ℕ} (hx : x < 2^256) (e : Code) {q n : ℕ} (hq : q < n) :
    (repeatBits n x).testBit (q*256+e.val) = x.testBit e.val := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    rw [repeatBits,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases q with
    | zero => simp [show ¬e.val ≥ 256 by omega]
    | succ q =>
      have hl : (q+1)*256+e.val ≥ 256 := by omega
      have hb : x < 2^((q+1)*256+e.val) :=
        hx.trans_le (Nat.pow_le_pow_right (by decide) hl)
      rw [Nat.testBit_lt_two_pow hb, show (q+1)*256+e.val-256 = q*256+e.val by omega,
        ih (by omega)]
      simp [hl]

def inside (n : ℕ) (i : Slot) := repeatBits n (column i)

theorem at_inside {n q : ℕ} (hq : q < n) (e : Code) (i : Slot) :
    (inside n i).testBit (q*256+e.val) = true ↔ i ∈ event e := by
  rw [inside, at_repeat (column_check i e).2 e hq, (column_check i e).1]
  simp [event]

def chooseBits (m u v : ℕ) : ℕ := (m &&& u) ||| (v ^^^ (v &&& m))

theorem at_choose (m u v k : ℕ) :
    (chooseBits m u v).testBit k = true ↔
      (if m.testBit k then u else v).testBit k = true := by
  rw [chooseBits,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_and]
  cases hm : m.testBit k <;> simp

def permitted (n : ℕ) (i j k : Slot) : ℕ :=
  let y w := repeatBits n (byLoad w)
  let z a := chooseBits (inside n k) (y (a+2)) (y a)
  let t a := chooseBits (inside n j) (z (a+3)) (z a)
  chooseBits (inside n i) (t 3) (t 0)

theorem at_permitted {n q : ℕ} (hq : q < n) (e : Code) (i j k : Slot)
    (h : (permitted n i j k).testBit (q*256+e.val) = true) :
    |weight (event e) i j k - ((event e).card : ℤ)| < 3 := by
  have fit : ∀ w : Fin 9, w.val ≠ 1 → w.val ≠ 4 → w.val ≠ 7 →
      (repeatBits n (byLoad w.val)).testBit (q*256+e.val) = true →
      |(w.val : ℤ) - ((event e).card : ℤ)| < 3 := by
    intro w h1 h4 h7 a
    obtain ⟨bd,good⟩ := load_check w h1 h4 h7 e
    rw [at_repeat bd e hq] at a
    rw [← count_eq]
    exact good a
  unfold permitted at h
  dsimp only at h
  unfold weight
  by_cases hi : i ∈ event e <;> by_cases hj : j ∈ event e <;> by_cases hk : k ∈ event e <;>
    simp only [at_choose, at_inside hq, hi, hj, hk, if_true, if_false] at h ⊢
  all_goals first
    | exact fit 8 (by decide) (by decide) (by decide) h
    | exact fit 6 (by decide) (by decide) (by decide) h
    | exact fit 5 (by decide) (by decide) (by decide) h
    | exact fit 3 (by decide) (by decide) (by decide) h
    | exact fit 2 (by decide) (by decide) (by decide) h
    | exact fit 0 (by decide) (by decide) (by decide) h

end Msverify.K3.Eight.Check
