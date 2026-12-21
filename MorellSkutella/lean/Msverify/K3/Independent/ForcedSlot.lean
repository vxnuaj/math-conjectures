import Msverify.K3.Independent.BackBoxes

namespace Msverify.K3.Game.Back

abbrev d443 : Fin 3 → ℕ := ![4,4,3]

def two : List ℕ := [
  0x0f0, 0x00f, 0x103, 0x071, 0x031, 0x04c, 0x04d, 0x0cd,
  0x04d, 0x107, 0x007, 0x130, 0x078, 0x087, 0x00f, 0x007,
  0x108, 0x10b, 0x17b, 0x01b, 0x083, 0x483, 0x5e3, 0x063,
  0x184, 0x125, 0x421, 0x063, 0x0a3, 0x023, 0x423, 0x184,
  0x1c4, 0x203, 0x0c5, 0x045, 0x4a0, 0x4a1, 0x5a1, 0x1a1,
  0x223, 0x023, 0x244, 0x1c4, 0x423, 0x047, 0x007, 0x240,
  0x243, 0x3c3, 0x0c3, 0x421, 0x039, 0x739, 0x039, 0x304,
  0x21c, 0x414, 0x035, 0x115, 0x015, 0x415, 0x308, 0x328]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem dead : rewind d443 4 11 two [(2047,2047,768)] = [] := by decide +kernel

def short := two.take 1 ++ two.drop 2

abbrev d332 : Fin 3 → ℕ := ![3,3,2]

def gap : List ℕ := [
  0x15, 0x30, 0x5, 0x31, 0xf1, 0x61, 0x3, 0xb, 0x9b, 0x98, 0x5,
  0x19, 0x18, 0x3, 0x13, 0x93, 0x13, 0x7, 0xc, 0x1c, 0x7c, 0x3]

def mixed := gap.take 1 ++ gap.drop 3

def target (i : Fin 11) : Fin 3 := if i.val < 4 then 0 else if i.val < 8 then 1 else 2
def shifted (i : Fin 11) : Fin 3 :=
  if (29:ℕ).testBit i.val then 0 else if (1248:ℕ).testBit i.val then 1 else 2

theorem supply : Copies target d443 ∧ Copies shifted d443 := by
  constructor <;> intro i <;> fin_cases i <;> decide

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem short_dead :
    rewind d443 4 11 short [(13,1248,770),(29,224,770),(29,1248,512)] = [] := by
  decide +kernel

theorem gap_dead : rewind d332 3 8 gap [(32,193,22)] = [] := by decide +kernel

theorem mixed_dead : rewind d332 3 8 mixed [(32,224,255),(32,255,2)] = [] := by decide +kernel

theorem no_light (f : Fin 3 → Fin 11) (h : Run d443 4 (two.map (set 11)) f) :
    f 2 ≠ 8 ∧ f 2 ≠ 9 := by
  have ha : ∀ i : Fin 11, (2047:ℕ).testBit i.val := by decide
  have hh : ¬ (768:ℕ).testBit (f 2).val := by
    intro hp
    exact nonempty (T:=[(2047,2047,768)]) h
      ⟨_,List.mem_cons_self,ha _,ha _,hp⟩ dead
  exact ⟨fun e => hh (by rw [e]; decide),fun e => hh (by rw [e]; decide)⟩

theorem fixed_light (f : Fin 3 → Fin 11) (ht : ∀ i, target (f i) = i)
    (h : Run d443 4 (two.map (set 11)) f) : f 2 = 10 := by
  have hh : ∀ i : Fin 11, target i = 2 → i ≠ 8 → i ≠ 9 → i = 10 := by decide
  exact hh _ (ht 2) (no_light f h).1 (no_light f h).2

theorem fixed_pair (f : Fin 3 → Fin 11) (ht : ∀ i, shifted (f i) = i)
    (h : Run d443 4 (short.map (set 11)) f) :
    f 0 = 4 ∧ f 1 = 10 ∧ (f 2 = 1 ∨ f 2 = 8) := by
  have a : ∀ i : Fin 11, shifted i = 0 → (29:ℕ).testBit i.val ∧
      (i ≠ 4 → (13:ℕ).testBit i.val) := by decide
  have b : ∀ i : Fin 11, shifted i = 1 → (1248:ℕ).testBit i.val ∧
      (i ≠ 10 → (224:ℕ).testBit i.val) := by decide
  have c : ∀ i : Fin 11, shifted i = 2 → (770:ℕ).testBit i.val ∧
      (¬ (i = 1 ∨ i = 8) → (512:ℕ).testBit i.val) := by decide
  obtain ⟨ha,ha'⟩ := a _ (ht 0)
  obtain ⟨hb,hb'⟩ := b _ (ht 1)
  obtain ⟨hc,hc'⟩ := c _ (ht 2)
  by_contra hn
  apply nonempty (T:=[(13,1248,770),(29,224,770),(29,1248,512)]) h _ short_dead
  by_cases e : f 0 = 4
  · by_cases e' : f 1 = 10
    · exact ⟨(29,1248,512),by simp,ha,hb,hc' (fun u => hn ⟨e,e',u⟩)⟩
    exact ⟨(29,224,770),by simp,ha,hb' e',hc⟩
  exact ⟨(13,1248,770),by simp,ha' e,hb,hc⟩

theorem disjoint_gap (f : Fin 3 → Fin 8) (h : Run d332 3 (gap.map (set 8)) f) :
    ¬ In (32,193,22) f :=
  fun hh => nonempty (T:=[(32,193,22)]) h ⟨_,List.mem_cons_self,hh⟩ gap_dead

theorem mixed_gap (f : Fin 3 → Fin 8) (h : Run d332 3 (mixed.map (set 8)) f) :
    ¬ (In (32,224,255) f ∨ In (32,255,2) f) := by
  intro hh
  apply nonempty (T:=[(32,224,255),(32,255,2)]) h _ mixed_dead
  exact hh.elim (fun a => ⟨_,by exact List.mem_cons_self,a⟩)
    (fun b => ⟨(32,255,2),by simp,b⟩)

end Msverify.K3.Game.Back
