/-
Full normalized words with independently named slots, including
target-zero entries. This is the one-way relaxation of Q1-01/02 and 20.
The numerical upper constraints in the two schemes are different.
-/
import Msverify.K3.Q1.PC1OrderedModel
import Msverify.K3.Q1.RunCompression

namespace Msverify.K3.Q1.Word

noncomputable section

inductive ExitKind
  | thin | mid | star
  deriving DecidableEq, Repr

def ExitKind.units : ExitKind → ℕ
  | .thin | .star => 1
  | .mid => 2

def ExitKind.cost (p : Parameters) (pc : Bool) : ExitKind → ℝ
  | .thin => 1
  | .mid => if pc then 1 + p.beta else 2 + p.beta
  | .star => 1 + p.beta

def ExitKind.thirdCap : ExitKind → ℝ
  | .star => 0
  | _ => 1

abbrev Atom (A : Type*) := RunAtom (A × EntryKind) (A × ExitKind)

/-- Left summands are the zero-target entries. The A-coordinate
names the mass variable (take fresh names for unrestricted slots). -/
abbrev Slot (A : Type*) := Sum A (Atom A)

variable {A : Type*}

def key : Slot A → A
  | .inl a | .inr (.entry (a, _)) | .inr (.exit (a, _)) => a

def keep : Slot A → Option (Atom A)
  | .inl _ => none
  | .inr t => some t

def atomRaw : Atom A → ℤ
  | .entry (_, k) => k.target
  | .exit (_, e) => -(e.units : ℤ)

def atomStars : Atom A → ℕ
  | .exit (_, .star) => 1
  | _ => 0

def raw : Slot A → ℤ
  | .inl _ => 0
  | .inr t => atomRaw t

def stars : Slot A → ℕ
  | .inl _ => 0
  | .inr t => atomStars t

def signed (f : A → ℝ) : Slot A → ℝ
  | .inl a | .inr (.entry (a, _)) => f a
  | .inr (.exit (a, _)) => -f a

def net (w : List (Slot A)) (f : A → ℝ) : ℝ :=
  (w.map (signed f)).sum

theorem net_add (w : List (Slot A)) (f g : A → ℝ) :
    net w (fun a => f a + g a) = net w f + net w g := by
  induction w with
  | nil => simp [net]
  | cons t w ih =>
    have hs : signed (fun a => f a + g a) t = signed f t + signed g t := by
      rcases t with a | (⟨a,k⟩ | ⟨a,e⟩) <;> simp [signed, add_comm]
    unfold net at *
    simp only [List.map_cons, List.sum_cons, hs, ih]
    ring

structure Shape (A : Type*) where
  p : Parameters
  pc : Bool
  src : Bool
  term : Fin 3 → Bool
  word : List (Slot A)

namespace Shape

variable (w : Shape A)

def retained := w.word.filterMap keep
def nstar := (w.word.map stars).sum
def balance := (w.word.map raw).sum
def valid : Prop := if w.pc then w.src = false ∧ w.nstar = 1 else w.nstar = 0
def I := terminalCount (w.term 0) (w.term 1) (w.term 2)
def H := terminalWeight w.p (w.term 0) (w.term 1) (w.term 2)
def violation : Prop := 1 + w.I ≤ sourceBalance w.src + w.balance

def demand (i : Fin 3) : ℝ :=
  if i = 0 then 1 + w.p.alpha else if i = 1 then 1 + w.p.beta else 1

def debit (i : Fin 3) : ℝ := if w.src then w.demand i else 0
def credit (i : Fin 3) : ℝ := if w.term i then w.demand i else 0

def expr (p : Parameters) (u v : ℝ) :=
  p.beta * (v / (1 + p.beta)) - p.alpha * (1 - u / (1 + p.alpha))

def rounded (p : Parameters) (u v z : ℝ) :=
  u / (1 + p.alpha) + v / (1 + p.beta) + z

theorem corrected (p : Parameters) (u v z : ℝ) :
    rounded p u v z + expr p u v = u + v + z - p.alpha := by
  have h1 : 0 < 1 + p.alpha := by linarith [p.alpha_pos]
  have h2 : 0 < 1 + p.beta := by linarith [p.beta_pos]
  unfold rounded expr
  field_simp
  ring

/-- Branch A includes its sign condition. The branch-B row
alone suffices when the rounded load already clears the threshold. -/
theorem branches_iff (p : Parameters) (u v z t : ℝ) :
    (0 ≤ expr p u v ∧ t + p.alpha < u + v + z) ∨ t < rounded p u v z ↔
      t < rounded p u v z + max (expr p u v) 0 := by
  have hid := corrected p u v z
  by_cases h : 0 ≤ expr p u v
  · rw [max_eq_left h]
    constructor
    · rintro (⟨_, h'⟩ | h') <;> linarith
    · intro h'
      exact .inl ⟨h, by linarith⟩
  · simp [h, max_eq_right (le_of_not_ge h)]

/-- The only excluded positive branch through target three cannot
satisfy its strict row, even on the boundary of all three boxes. -/
theorem no_b3 (p : Parameters) {u v z : ℝ}
    (h1 : u ≤ 1 + p.alpha) (h2 : v ≤ 1 + p.beta) (h3 : z ≤ 1) :
    ¬ 3 < rounded p u v z := by
  have hu := (div_le_one (by linarith [p.alpha_pos] : 0 < 1 + p.alpha)).2 h1
  have hv := (div_le_one (by linarith [p.beta_pos] : 0 < 1 + p.beta)).2 h2
  unfold rounded
  linarith

abbrev Flows (A : Type*) := Fin 3 → A → ℝ

def branch (x : Flows A) (a : A) (k : EntryKind) : Prop :=
  if k.isAnchor then
    0 ≤ expr w.p (x 0 a) (x 1 a) ∧
      (k.target : ℝ) + w.p.alpha < x 0 a + x 1 a + x 2 a
  else (k.target : ℝ) < rounded w.p (x 0 a) (x 1 a) (x 2 a)

/-- The configuration before the purely combinatorial violation test. -/
structure Full (x : Flows A) : Prop where
  boxes : ∀ t ∈ w.word, ∀ i, 0 ≤ x i (key t) ∧ x i (key t) ≤ w.demand i
  entry : ∀ a k, .inr (.entry (a,k)) ∈ w.word → w.branch x a k
  exit : ∀ a e, .inr (.exit (a,e)) ∈ w.word →
    x 0 a + x 1 a + x 2 a < e.cost w.p w.pc
  zero : ∀ a, .inr (.exit (a,.star)) ∈ w.word → x 2 a = 0
  pre : ∀ l r, w.word = l ++ r → ∀ i,
    -w.debit i ≤ net l (x i) ∧ net l (x i) ≤ w.demand i - w.debit i
  last : ∀ i, net w.word (x i) = w.credit i - w.debit i

inductive Group
  | pair | third
  deriving DecidableEq

abbrev Values (A : Type*) := Group → A → ℝ

def grouped (x : Flows A) : Values A
  | .pair => fun a => x 0 a + x 1 a
  | .third => x 2

def width : Group → ℝ
  | .pair => 2 + w.p.alpha + w.p.beta
  | .third => 1

def start (g : Group) := if w.src then w.width g else 0

def finish : Group → ℝ
  | .pair => w.credit 0 + w.credit 1
  | .third => w.credit 2

def slack (p : Parameters) (k : EntryKind) (u v : ℝ) :=
  if k.isAnchor then u + v - (k.target + p.alpha)
  else u / (1 + p.beta) + v - k.target

structure Grouped (y : Values A) : Prop where
  boxes : ∀ t ∈ w.word, ∀ g, 0 ≤ y g (key t) ∧ y g (key t) ≤ w.width g
  entry : ∀ a k, .inr (.entry (a,k)) ∈ w.word →
    0 < slack w.p k (y .pair a) (y .third a)
  /-- The second (d₁-denominator) envelope in the historical LP.
  The symbolic certificates only spend the first envelope. -/
  alt : ∀ a k, .inr (.entry (a,k)) ∈ w.word → k.isAnchor = false →
    (k.target : ℝ) - 1 + (1 + w.p.beta) / (1 + w.p.alpha) <
      y .pair a / (1 + w.p.alpha) + y .third a
  exit : ∀ a e, .inr (.exit (a,e)) ∈ w.word →
    y .pair a + y .third a < e.cost w.p w.pc
  zero : ∀ a, .inr (.exit (a,.star)) ∈ w.word → y .third a = 0
  pre : ∀ l r, w.word = l ++ r → ∀ g,
    -w.start g ≤ net l (y g) ∧ net l (y g) ≤ w.width g - w.start g
  last : ∀ g, net w.word (y g) = w.finish g - w.start g

theorem envelope (p : Parameters) {u : ℝ} (hu : 0 ≤ u) (v z : ℝ) :
    rounded p u v z ≤ (u + v) / (1 + p.beta) + z := by
  have hd : 0 < 1 + p.beta := by linarith [p.beta_pos]
  have h := div_le_div_of_nonneg_left hu hd
    (show 1 + p.beta ≤ 1 + p.alpha by linarith [p.beta_le_alpha])
  unfold rounded
  rw [add_div]
  linarith

theorem envelope_alt (p : Parameters) (u : ℝ) {v : ℝ} (hv : v ≤ 1 + p.beta) (z : ℝ) :
    rounded p u v z - 1 + (1 + p.beta) / (1 + p.alpha) ≤
      (u + v) / (1 + p.alpha) + z := by
  have hd : 0 < 1 + p.beta := by linarith [p.beta_pos]
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hd
    (show 1 + p.beta ≤ 1 + p.alpha by linarith [p.beta_le_alpha])
  rw [sub_div, sub_div, div_self hd.ne'] at h
  unfold rounded
  rw [add_div u v]
  linarith

theorem pairWidth : w.width .pair = w.demand 0 + w.demand 1 := by
  norm_num [width, demand]
  ring

theorem pairStart : w.start .pair = w.debit 0 + w.debit 1 := by
  simp only [start, w.pairWidth, debit]
  split <;> simp

theorem demand_two : w.demand 2 = 1 := by
  simp [demand, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem thirdStart : w.start .third = w.debit 2 := by
  simp only [start, width, debit, w.demand_two]

theorem terminal_finish : w.finish .pair + w.finish .third = w.H := by
  simp only [finish, H, terminalWeight, credit, w.demand_two]
  norm_num [demand]

theorem terminal_third : w.finish .third = if w.term 2 then 1 else 0 := by
  simp only [finish, credit, w.demand_two]

variable {w}

/-- Q1-02 for any full word, with or without a violation. -/
theorem Full.group {x : Flows A} (h : w.Full x) : w.Grouped (grouped x) := by
  constructor
  · intro t ht g
    cases g
    · rw [w.pairWidth]
      exact ⟨add_nonneg (h.boxes t ht 0).1 (h.boxes t ht 1).1,
        add_le_add (h.boxes t ht 0).2 (h.boxes t ht 1).2⟩
    · have hh := h.boxes t ht 2
      norm_num [grouped, width, demand] at hh ⊢
      exact hh
  · intro a k hk
    have hr := h.entry a k hk
    have hn : 0 ≤ x 0 a := (h.boxes _ hk 0).1
    unfold branch at hr
    simp only [grouped, slack]
    split
    · rename_i hb
      rw [if_pos hb] at hr
      exact sub_pos.mpr hr.2
    · rename_i hb
      rw [if_neg hb] at hr
      exact sub_pos.mpr (hr.trans_le (envelope w.p hn (x 1 a) (x 2 a)))
  · intro a k hk he
    have hr := h.entry a k hk
    simp only [branch, he, Bool.false_eq_true, if_false] at hr
    have hv : x 1 a ≤ 1 + w.p.beta := by
      have hv' : x 1 a ≤ w.demand 1 := (h.boxes _ hk 1).2
      simpa [demand] using hv'
    simp only [grouped]
    linarith [envelope_alt w.p (x 0 a) hv (x 2 a)]
  · exact h.exit
  · exact h.zero
  · intro l r hs g
    cases g
    · rw [w.pairStart, w.pairWidth]
      simp only [grouped, net_add]
      constructor <;> linarith [h.pre l r hs 0, h.pre l r hs 1]
    · rw [w.thirdStart]
      have hh := h.pre l r hs 2
      norm_num [grouped, width, demand] at hh ⊢
      exact hh
  · intro g
    cases g
    · rw [w.pairStart]
      simp only [grouped, net_add, finish, h.last]
      ring
    · rw [w.thirdStart]
      exact h.last 2

end Shape
end
end Msverify.K3.Q1.Word
