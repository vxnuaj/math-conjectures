/- One priced arc and an arbitrary number of middle blocks. See Unbounded.md. -/
import Msverify.Question
import Msverify.Shared.IntegralPathDecomposition
import Msverify.EstablishedBounds.Separation

namespace Msverify.Unbounded
open EstablishedBounds

abbrev Node (n : ℕ) := Option (Fin 16 ⊕ (Fin n × Fin 25) ⊕ Fin 11)
abbrev Arc (n : ℕ) := Fin 23 ⊕ (Fin n × Fin 38) ⊕ Fin 15
abbrev Endpt (r : ℕ) := Option (Fin r ⊕ Fin 4)

variable {n r : ℕ}

def pn (v : Fin 16) : Node n := some (.inl v)
def mn (i : Fin n) (v : Fin 25) : Node n := some (.inr (.inl (i,v)))
def tn (v : Fin 11) : Node n := some (.inr (.inr v))
def sink (b : Fin 4) : Node n := pn (b.castLE (by decide))

def port (j : Fin (n+1)) (b : Fin 4) : Node n :=
  Fin.lastCases (tn (b.castLE (by decide))) (fun i => mn i (b.castLE (by decide))) j

def loc (v : Fin r) : Endpt r := some (.inl v)
def wire (b : Fin 4) : Endpt r := some (.inr b)

def land (u : Fin r → Node n) (j : Fin (n+1)) : Endpt r → Node n
  | none => none
  | some (.inl v) => u v
  | some (.inr b) => port j b

/-- In this file the arcs of each block are indexed by increasing row number
in Six.md. The extra arc in P is 22. -/
def pt : Fin 23 → Endpt 16 :=
  ![loc 7,loc 5,loc 8,loc 4,loc 10,loc 6,loc 12,loc 6,loc 7,loc 13,loc 9,loc 15,
    wire 0,loc 10,loc 11,loc 13,loc 12,wire 1,loc 14,wire 2,loc 15,wire 3,none]
def ph : Fin 23 → Fin 16 :=
  ![0,1,2,3,4,4,5,5,6,7,8,8,9,9,10,11,11,12,13,14,14,15,0]
def mt : Fin 38 → Endpt 25 :=
  ![loc 4,loc 8,loc 10,loc 4,loc 5,loc 6,loc 0,loc 7,loc 12,loc 7,loc 8,loc 9,
    loc 13,loc 23,loc 17,loc 10,loc 11,loc 14,loc 12,loc 20,loc 15,loc 14,loc 16,
    none,loc 16,loc 18,loc 21,loc 18,loc 19,loc 22,loc 20,loc 21,wire 1,loc 24,
    loc 23,wire 3,wire 2,wire 0]
def mh : Fin 38 → Fin 25 :=
  ![3,3,1,1,4,5,5,0,6,6,7,8,9,9,2,2,10,11,11,12,13,13,14,15,15,16,17,17,18,
    19,19,20,21,22,22,23,24,24]
def tt : Fin 15 → Endpt 11 :=
  ![loc 4,loc 6,loc 9,loc 4,loc 5,loc 7,loc 10,loc 6,loc 8,none,loc 8,loc 9,loc 0,loc 10,none]
def th : Fin 15 → Fin 11 := ![1,1,3,3,4,5,2,2,6,7,7,8,9,0,10]

def pack {α : Type} (p : Fin 23 → α) (m : Fin n → Fin 38 → α) (t : Fin 15 → α) : Arc n → α
  | .inl a => p a
  | .inr (.inl (i,a)) => m i a
  | .inr (.inr a) => t a

def tail (n : ℕ) : Arc n → Node n :=
  pack (land pn 0 ∘ pt) (fun i => land (mn i) i.succ ∘ mt) (land tn (Fin.last n) ∘ tt)
def head (n : ℕ) : Arc n → Node n :=
  pack (pn ∘ ph) (fun i => mn i ∘ mh) (tn ∘ th)

def D (n : ℕ) : ℤ := n + 21
def gap (j : Fin (n+1)) : ℤ := n + 2 - (j.val : ℤ)
def qty (d : ℤ) : Fin 4 → ℤ := ![d,d,d,d-4]
def px (d : ℤ) : Fin 23 → ℤ :=
  ![d-18,d,d,d-4,d-15,11,10,d-10,d+1,2*d-17,d-3,3,d-19,16,d+1,12,d-11,
    d-1,2*d-5,d-1,d-4,d-1,18]
def mx (d h : ℤ) : Fin 38 → ℤ :=
  ![12,d-13,10,d-11,d+1,d-5,6,h+6,h+2,d-7-h,d-1,2*d-14,d+3,d-17,8,d-9,
    d+1,d-5,6,h+8,d-1,4,d-1,1,d-2,2*d-3,4,4,2*d+1,d+14+h,d-13-h,d-5,d-1,
    d+h-2,16,d-1,d-1,h-1]
def tx (d : ℤ) : Fin 15 → ℤ :=
  ![7,d-8,11,d-12,d-5,d-5,d-4,3,d-5,4,d-9,2*d-14,2*d-3,2*d-1,3*d-5]
def ref (n : ℕ) : Arc n → ℤ :=
  pack (px (D n)) (fun i => mx (D n) (gap i.castSucc)) (tx (D n))

def x (n : ℕ) (a : Arc n) : ℝ := ref n a
def demand (n : ℕ) (i : Fin 4) : ℝ := qty (D n) i
def price (a : Arc n) : ℝ := if a = .inl 22 then 1 else 0

abbrev Routes (n : ℕ) := Routing (tail n) (head n) none sink
def load (p : Routes n) := routingLoad (tail n) (head n) (demand n) p

/-- The strengthened goal includes a strict two-sided witness. -/
def Family (n : ℕ) : Prop :=
  C1.Acyclic (tail n) (head n) ∧ Function.Injective (sink (n:=n)) ∧
  (∀ i, sink (n:=n) i ≠ none) ∧ (∀ i, 0 < demand n i) ∧
  C1.EquationOne (tail n) (head n) none sink (demand n) (x n) ∧
  (∀ a, 0 < x n a) ∧ (∀ a : Arc n, 0 ≤ price a) ∧
  C1.largest (demand n) = n + 21 ∧ cost price (x n) = 18 ∧
  (∃ p : Routes n, ∀ a, |load p a - x n a| ≤ (n:ℝ) + 16) ∧
  ∀ p : Routes n, (∀ a, |load p a - x n a| ≤ C1.largest (demand n)) →
    cost price (load p) = (n:ℝ) + 21


def dp : Fin 16 → ℕ := ![0,0,0,0,8,10,11,13,14,16,17,18,19,21,22,23]
def dm : Fin 25 → ℕ :=
  ![29,26,36,24,27,28,30,31,33,34,37,38,39,40,41,42,43,44,45,46,47,49,52,53,58]
def dt : Fin 11 → ℕ := ![67,50,60,54,55,57,61,62,63,65,69]

def depth : Node n → ℕ
  | none => 70 * (n+2)
  | some (.inl v) => dp v
  | some (.inr (.inl (i,v))) => 70 * (i.val+1) + dm v
  | some (.inr (.inr v)) => 70 * (n+1) + dt v

theorem port_depth (j : Fin (n+1)) (b : Fin 4) :
    70 * (j.val+1) ≤ depth (port j b) := by
  induction j using Fin.lastCases with
  | last => simp [port,depth,tn]
  | cast i => simp [port,depth,mn]

def before (d : Fin r → ℕ) (w : Endpt r) (v : Fin r) : Prop :=
  d v < 70 ∧ ∀ u, w = loc u → d v < d u

instance (d : Fin r → ℕ) (w : Endpt r) (v : Fin r) : Decidable (before d w v) := by
  unfold before
  infer_instance

theorem backwards {d : Fin r → ℕ} {w : Endpt r} {v : Fin r}
    {j : Fin (n+1)} {f : Fin r → Node n} {k : ℕ}
    (pos : ∀ u, depth (f u) = 70*k + d u) (le : k ≤ j.val)
    (h : before d w v) :
    depth (f v) < depth (land f j w) ∧ depth (f v) < 70*(n+2) := by
  have b := h.1
  rw [pos]
  constructor
  · rcases w with _|u|i
    · change _ < 70*(n+2)
      omega
    · change _ < depth (f u)
      rw [pos]
      exact Nat.add_lt_add_left (h.2 _ rfl) _
    · change _ < depth (port j i)
      have := port_depth j i
      omega
  · omega

set_option maxHeartbeats 2000000 in
theorem dag (n : ℕ) : IsRankedDAG (tail n) (head n) := by
  have p : ∀ a, before dp (pt a) (ph a) := by decide +kernel
  have m : ∀ a, before dm (mt a) (mh a) := by decide +kernel
  have t : ∀ a, before dt (tt a) (th a) := by decide +kernel
  refine ⟨fun v => 70*(n+2) - depth v, fun a => ?_⟩
  suffices depth (head n a) < depth (tail n a) ∧ depth (head n a) < 70*(n+2) by dsimp only; omega
  rcases a with a|⟨i,a⟩|a
  · exact backwards (j:=0) (k:=0) (f:=pn) (by intro u; simp [depth,pn]) (by simp) (p a)
  · exact backwards (j:=i.succ) (k:=i.val+1) (f:=mn i) (fun _ => rfl) le_rfl (m a)
  · have h : ∀ a, tt a = none ∨ ∃ v, tt a = loc v := by decide +kernel
    change depth (tn (n:=n) (th a)) < depth (land tn (Fin.last n) (tt a)) ∧
      depth (tn (n:=n) (th a)) < 70*(n+2)
    have b := (t a).1
    rcases h a with hz|⟨v,hv⟩
    · rw [hz]
      simp only [tn,depth,land]
      omega
    · have cmp := (t a).2 v hv
      rw [hv]
      simp only [loc,land,tn,depth]
      omega

end Msverify.Unbounded
