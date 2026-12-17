import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

namespace IntervalCover
abbrev Class := ℕ × ℕ
abbrev Classes := List Class
def Hits (c : Class) (x : ℕ) := x % c.2 = c.1
def LabelAt (l : Classes) (x m : ℕ) := ∃ c ∈ l, c.2 = m ∧ Hits c x
def Has963 (n : ℕ) (l : Classes) :=
  ∃ x, x+2 < n ∧ LabelAt l x 9 ∧ LabelAt l (x+1) 6 ∧ LabelAt l (x+2) 3

def Valid (n : ℕ) (l : Classes) :=
  (∀ c ∈ l, 2 ≤ c.2 ∧ c.1 < c.2) ∧ (l.map Prod.snd).Nodup ∧
  (∀ c ∈ l, ∃ x y, x < y ∧ y < n ∧ Hits c x ∧ Hits c y)

def Cover (n : ℕ) (l : Classes) :=
  Valid n l ∧ (∀ x < n, ∃! c, c ∈ l ∧ Hits c x)

def Present (l : Classes) (m : ℕ) := m ∈ l.map Prod.snd
def A (n : ℕ) := ∃ l, Cover n l ∧ (∀ c ∈ l, c.2 % 3 ≠ 0) ∧ (82 ≤ n → Present l 2)
def B (n : ℕ) := ∃ l, Cover n l ∧ Has963 n l ∧ (∀ c ∈ l, 3 ∣ c.2)
def Small (n : ℕ) := ∃ l, Cover n l ∧ (∀ c ∈ l, 3 ≤ c.2) ∧ (25 ≤ n → Has963 n l)

/-- The first k terms of a progression, as a bit set. -/
def bits (a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^a ||| (bits a m k <<< m)

lemma bits_hit {a m : ℕ} (ha : a < m) (k x : ℕ) (hx : x < k*m) :
    (bits a m k).testBit x = true ↔ x%m = a := by
  induction k generalizing x with
  | zero => simp at hx
  | succ k ih =>
    rw [Nat.succ_mul] at hx
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow]
    by_cases hm : x < m
    · simp [Nat.mod_eq_of_lt hm, show ¬ x ≥ m by omega, eq_comm]
    · have he : a ≠ x := by omega
      simp [he, show x ≥ m by omega, ih (x-m) (by omega), ← Nat.mod_eq_sub_mod (by omega : x ≥ m)]

def mask (n : ℕ) (c : Class) :=
  bits c.1 c.2 (n / c.2 + 1) % 2^n

lemma mask_hit {n x : ℕ} {c : Class} (hx : x < n) (ha : c.1 < c.2) :
    (mask n c).testBit x = true ↔ Hits c x := by
  have hm := Nat.mod_lt n (by omega : 0 < c.2)
  have he := Nat.mod_add_div n c.2
  simp only [mask, Nat.testBit_mod_two_pow, hx, decide_true, Bool.true_and]
  exact bits_hit ha _ x (by rw [Nat.succ_mul, Nat.mul_comm]; omega)

def unionMask (n : ℕ) : Classes → ℕ
  | [] => 0
  | c::l => mask n c ||| unionMask n l

def separated (n : ℕ) : Classes → Bool
  | [] => true
  | c::l => (mask n c &&& unionMask n l == 0) && separated n l

private theorem bit_iff {n x : ℕ} (hx : x < n) {l : Classes}
    (ha : ∀ c ∈ l, 2 ≤ c.2 ∧ c.1 < c.2) :
    (unionMask n l).testBit x = true ↔ ∃ c ∈ l, Hits c x := by
  induction l with
  | nil => simp [unionMask]
  | cons c l ih =>
    rw [unionMask,Nat.testBit_or,Bool.or_eq_true,mask_hit hx (ha c (by simp)).2,
      ih (fun b hb => ha b (by simp [hb]))]
    simp

private lemma unique {n x : ℕ} (hx : x < n) {l : Classes}
    (ha : ∀ c ∈ l, 2 ≤ c.2 ∧ c.1 < c.2) (hs : separated n l = true)
    {a b : Class} (h1 : a ∈ l) (h2 : b ∈ l) (ha' : Hits a x) (hb' : Hits b x) : a = b := by
  induction l with
  | nil => simp at h1
  | cons c l ih =>
    simp only [separated,Bool.and_eq_true,beq_iff_eq] at hs
    have ht : ∀ d ∈ l, 2 ≤ d.2 ∧ d.1 < d.2 := fun d hd => ha d (by simp [hd])
    have no : Hits c x → ∀ d ∈ l, Hits d x → False := by
      intro hc d hd hh
      have hh' := congrArg (fun y : ℕ => y.testBit x) hs.1
      simp only [Nat.testBit_and, (mask_hit hx (ha c (by simp)).2).mpr hc,
        (bit_iff hx ht).mpr ⟨d,hd,hh⟩] at hh'
      simp at hh'
    rcases List.mem_cons.mp h1 with rfl|h1 <;> rcases List.mem_cons.mp h2 with he|h2
    · exact he.symm
    · exact (no ha' b h2 hb').elim
    · subst b; exact (no hb' a h1 ha').elim
    · exact ih ht hs.2 h1 h2

def check (n : ℕ) (l : Classes) : Bool :=
  l.all (fun c => decide (2 ≤ c.2 ∧ c.1 < c.2 ∧ c.1+c.2 < n)) &&
  decide (l.map Prod.snd).Nodup && separated n l && (unionMask n l == 2^n-1)

theorem sound {n : ℕ} {l : Classes} (h : check n l = true) : Cover n l := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨h,hd⟩,hs⟩,hu⟩ := h
  have ha : ∀ c ∈ l, 2 ≤ c.2 ∧ c.1 < c.2 :=
    fun c hc => ⟨(h c hc).1,(h c hc).2.1⟩
  refine ⟨⟨ha,hd,?_⟩,?_⟩
  · intro c hc
    obtain ⟨hm,hr,hb⟩ := h c hc
    exact ⟨c.1,c.1+c.2,by omega,hb,Nat.mod_eq_of_lt hr, by simp [Hits,Nat.mod_eq_of_lt hr]⟩
  · intro x hx
    obtain ⟨c,hc,he⟩ := (bit_iff hx ha).mp (by rw [hu, Nat.testBit_two_pow_sub_one]; simp [hx])
    exact ⟨c,⟨hc,he⟩,fun d h => unique hx ha hs h.1 hc h.2 he⟩

def label (l : Classes) (x m : ℕ) := l.any fun c => decide (c.2 = m ∧ x%c.2 = c.1)
def ordered (n x : ℕ) (l : Classes) :=
  decide (x+2 < n) && label l x 9 && label l (x+1) 6 && label l (x+2) 3

lemma ordered_sound {n x : ℕ} {l : Classes} (h : ordered n x l = true) : Has963 n l := by
  simp only [ordered,label,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  exact ⟨x,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

inductive Kind | coprime | multiple | small
def Target : Kind → ℕ → Prop
  | .coprime => A
  | .multiple => B
  | .small => Small

def extra (k : Kind) (n x : ℕ) (l : Classes) := match k with
  | .coprime => decide (n < 82) && l.all (fun c => decide (c.2 % 3 ≠ 0))
  | .multiple => ordered n x l && l.all (fun c => decide (3 ∣ c.2))
  | .small => l.all (fun c => decide (3 ≤ c.2)) && (decide (n < 25) || ordered n x l)

theorem row (k : Kind) (n x : ℕ) (l : Classes)
    (h : (check n l && extra k n x l) = true) : Target k n := by
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
  have cov := sound hc
  cases k <;> simp only [extra,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true] at he
  · exact ⟨l,cov,he.2,fun h => by have := he.1; omega⟩
  · exact ⟨l,cov,ordered_sound he.1,he.2⟩
  · exact ⟨l,cov,he.1,fun h => ordered_sound (he.2.resolve_left (by omega))⟩

def batch (k : Kind) : ℕ → ℕ → List (ℕ × Classes) → Bool
  | n, stop, [] => decide (stop = n)
  | n, stop, (x,l)::rs =>
      (check n l && extra k n x l) && batch k (n+1) stop rs

def Range (k : Kind) (a b : ℕ) := ∀ i, a ≤ i → i < b → Target k i

theorem fromBatch (k : Kind) (a b : ℕ) (rs : List (ℕ × Classes))
    (h : batch k a b rs = true) : Range k a b := by
  induction rs generalizing a with
  | nil =>
    simp [batch] at h
    intro i hi hi'
    omega
  | cons p rs ih =>
    rcases p with ⟨x,l⟩
    rw [batch,Bool.and_eq_true] at h
    intro i hi hi'
    by_cases he : i = a
    · subst i; exact row k a x l h.1
    · exact ih (a+1) h.2 i (by omega) hi'

theorem join {k : Kind} {a b c : ℕ} (hab : Range k a b) (hbc : Range k b c) :
    Range k a c := by
  intro i hi hi'
  exact if h : i < b then hab i hi h else hbc i (by omega) hi'

end IntervalCover
