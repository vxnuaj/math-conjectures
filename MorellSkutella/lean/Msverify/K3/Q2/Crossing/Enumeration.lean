/-
Certified route enumeration and row counts for the abstract and literal
crossing examples. Candidate lists are data. Kernel proofs check inclusion
of every path, validity and absence of duplicates before the census is used.
-/
import Msverify.K3.Q2.LastAnchor

namespace Msverify.K3.Q2.Crossing

open JointFractional

variable {V A : Type*} {tail head : A → V} {s : V} {t : Fin 3 → V}
  {tab : V → List (List A)}

/-- The fields of a nonempty simple directed path on a given arc list. -/
abbrev Valid (tail head : A → V) (s u : V) (l : List A) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.head?.map tail = some s ∧ l.getLast?.map head = some u ∧
  l.IsChain (fun a b => head a = tail b) ∧ (s :: l.map head).Nodup

theorem path_of_valid {l : List A} {u : V} (h : Valid tail head s u l) :
    ∃ p : DirectedPath tail head s u, p.arcs = l := by
  obtain ⟨hn, ha, hs, ht, hc, hv⟩ := h
  rw [List.head?_eq_some_head hn] at hs
  rw [List.getLast?_eq_some_getLast hn] at ht
  exact ⟨⟨l, hn, ha, Option.some.inj hs, Option.some.inj ht, hc, hv⟩, rfl⟩

/-- Prefix extension supplies completeness. Only the terminal lists
require both soundness and uniqueness. -/
structure Table (tail head : A → V) (s : V) (t : Fin 3 → V) (tab : V → List (List A)) : Prop where
  seed : [] ∈ tab s
  extend : ∀ a, ∀ l ∈ tab (tail a), l ++ [a] ∈ tab (head a)
  valid : ∀ i, ∀ l ∈ tab (t i), Valid tail head s (t i) l
  nodup : ∀ i, (tab (t i)).Nodup

private theorem Table.append (h : Table tail head s t tab)
    (l : List A) (hn : l ≠ []) (hc : l.IsChain (fun a b => head a = tail b))
    (r : List A) (hr : r ∈ tab (tail (l.head hn))) :
    r ++ l ∈ tab (head (l.getLast hn)) := by
  induction l generalizing r with
  | nil => contradiction
  | cons a l ih =>
    have hx := h.extend a r hr
    cases l with
    | nil => exact hx
    | cons b l =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hc
      rw [hab] at hx
      simpa only [List.append_assoc, List.singleton_append, List.getLast_cons_cons] using
        ih (by simp) ht (r ++ [a]) hx

theorem Table.complete (h : Table tail head s t tab) {u : V} (p : DirectedPath tail head s u) :
    p.arcs ∈ tab u := by
  have hx := h.append p.arcs p.arcs_ne_nil p.chain [] (by rw [p.start_eq]; exact h.seed)
  rwa [p.end_eq, List.nil_append] at hx

theorem Table.path (h : Table tail head s t tab) {i : Fin 3} {l : List A}
    (hl : l ∈ tab (t i)) : ∃ p : DirectedPath tail head s (t i), p.arcs = l :=
  path_of_valid (h.valid i l hl)

abbrev Triple (A : Type*) := List A × List A × List A

def routes (tab : V → List (List A)) (t : Fin 3 → V) : List (Triple A) :=
  List.product (tab (t 0)) (List.product (tab (t 1)) (tab (t 2)))

def encode (p : Routing tail head s t) : Triple A :=
  ((p 0).arcs, (p 1).arcs, (p 2).arcs)

theorem encode_injective : Function.Injective (encode (tail := tail) (head := head) (s := s)
    (t := t)) := by
  intro p q he
  simp only [encode, Prod.mk.injEq] at he
  funext i
  apply DirectedPath.ext
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2

theorem Table.routes_nodup (h : Table tail head s t tab) : (routes tab t).Nodup :=
  (h.nodup 0).product ((h.nodup 1).product (h.nodup 2))

theorem Table.mem_routes (h : Table tail head s t tab) (p : Routing tail head s t) :
    encode p ∈ routes tab t :=
  List.mem_product.mpr ⟨h.complete _, List.mem_product.mpr ⟨h.complete _, h.complete _⟩⟩

theorem Table.decode (h : Table tail head s t tab) {l : Triple A} (hl : l ∈ routes tab t) :
    ∃ p : Routing tail head s t, encode p = l := by
  obtain ⟨x, y, z⟩ := l
  obtain ⟨hx, hyz⟩ := List.mem_product.mp hl
  obtain ⟨hy, hz⟩ := List.mem_product.mp hyz
  obtain ⟨p, rfl⟩ := h.path (i := 0) hx
  obtain ⟨q, rfl⟩ := h.path (i := 1) hy
  obtain ⟨r, rfl⟩ := h.path (i := 2) hz
  exact ⟨triple (t := t) p q r, rfl⟩

variable [DecidableEq A]

def bit (l : List A) (a : A) : ℤ := if a ∈ l then 1 else 0

theorem bit_eq {u : V} (p : DirectedPath tail head s u) (a : A) :
    bit p.arcs a = p.flow a :=
  (arcListFlow_eq_indicator p.arc_nodup a).symm

/-- Active lower arcs need only include all arcs with positive lower. -/
structure Rules (A : Type*) where
  thin : List A
  mid : List A
  active : List A
  lower : A → ℤ

def Rules.T (r : Rules A) (a : A) := a ∈ r.thin

def Rules.M (r : Rules A) (a : A) := a ∈ r.mid

def Rules.Covers (r : Rules A) := ∀ a, a ∉ r.active → r.lower a ≤ 0

/-- The three independent row tests, in rejection order. -/
structure Result where
  lower : Bool
  mid : Bool
  thin : Bool
  deriving DecidableEq

def Result.good (x : Result) := x.lower && x.mid && x.thin

def Rules.test (r : Rules A) (l : Triple A) : Result :=
  let total := fun a => bit l.1 a + bit l.2.1 a + bit l.2.2 a
  ⟨r.active.all (fun a => decide (r.lower a ≤ total a)),
   r.mid.all (fun a => decide (bit l.1 a + bit l.2.1 a ≤ 1)),
   r.thin.all (fun a => decide (total a ≤ 1))⟩

theorem Rules.test_correct {r : Rules A} (hr : r.Covers) (p : Routing tail head s t) :
    ((r.test (encode p)).lower = true ↔
      ∀ a, r.lower a ≤ (p 0).flow a + (p 1).flow a + (p 2).flow a) ∧
    ((r.test (encode p)).mid = true ↔
      ∀ a, r.M a → (p 0).flow a + (p 1).flow a ≤ 1) ∧
    ((r.test (encode p)).thin = true ↔
      ∀ a, r.T a → (p 0).flow a + (p 1).flow a + (p 2).flow a ≤ 1) := by
  simp only [test, encode, List.all_eq_true, decide_eq_true_eq, bit_eq, M, T]
  refine ⟨⟨fun h a => ?_, fun h a _ => h a⟩, True.intro, True.intro⟩
  by_cases ha : a ∈ r.active
  · exact h a ha
  · exact (hr a ha).trans (add_nonneg (add_nonneg ((p 0).flow_nonneg a)
      ((p 1).flow_nonneg a)) ((p 2).flow_nonneg a))

theorem Rules.good_iff {r : Rules A} (hr : r.Covers) (p : Routing tail head s t) :
    (r.test (encode p)).good = true ↔ PathFeasible tail head s t r.T r.M r.lower p := by
  obtain ⟨hl, hm, ht⟩ := test_correct hr p
  simp only [Result.good, Bool.and_eq_true, hl, hm, ht]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.lower, h.mid⟩, h.thin⟩⟩

/-- First failure partition, successes, and successes upon deleting one row family. -/
structure Counts where
  failLower : ℕ
  failMid : ℕ
  failThin : ℕ
  accepted : ℕ
  dropLower : ℕ
  dropMid : ℕ
  dropThin : ℕ
  deriving DecidableEq

def census (r : Rules A) (ls : List (Triple A)) : Counts :=
  let z := ls.map r.test
  ⟨z.countP (fun x => !x.lower), z.countP (fun x => x.lower && !x.mid),
    z.countP (fun x => x.lower && x.mid && !x.thin), z.countP Result.good,
    z.countP (fun x => x.mid && x.thin), z.countP (fun x => x.lower && x.thin),
    z.countP (fun x => x.lower && x.mid)⟩

theorem Table.no_solution {r : Rules A} (h : Table tail head s t tab) (hr : r.Covers)
    (hc : (census r (routes tab t)).accepted = 0) :
    ¬ ∃ p, PathFeasible tail head s t r.T r.M r.lower p := by
  rintro ⟨p, hp⟩
  exact List.countP_eq_zero.mp hc (r.test (encode p))
    (List.mem_map.mpr ⟨encode p, h.mem_routes p, rfl⟩) ((Rules.good_iff hr p).mpr hp)

end Msverify.K3.Q2.Crossing
