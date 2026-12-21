/-
Exact forced and blocked arc tests for a Q2-09a residual, together with
a census over actual pairs of directed paths and distinct residual vectors.
-/
import Msverify.K3.Q2.Selectors.Carriers

namespace Msverify.K3.Q2.Selectors

open Crossing EntryCount Foundation JointFractional

variable {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (ν : A → ℤ)

noncomputable def forcedCount : ℕ := Nat.card {a // ν a < X.undiscountedLower a}

def Completes : Prop := ∃ P, CarrierPathFeasible X P (fun a => ν a + P.flow a)

def MinForced : Prop :=
  ShiftedResidualFeasible X ν ∧
    ∀ μ, ShiftedResidualFeasible X μ → forcedCount X ν ≤ forcedCount X μ

omit [DecidableEq A] in
theorem shifted_iff :
    ShiftedResidualFeasible X ν ↔
      (∀ a, max (X.undiscountedLower a - 1) 0 ≤ ν a) ∧
      (∀ a, X.Thin a → ν a ≤ 1) ∧
      (∀ a, X.Mid a → ν a ≤ 1) ∧
      (∀ v, div tail head ν v = lowerSupply tail head I v) := by
  constructor
  · intro h
    refine ⟨fun a => (h.1 a).1, ?_, ?_, h.2⟩
    · exact fun a ha => (h.1 a).2 1 (by simp [shiftedResidualUpper, simultaneousCapUpper, ha])
    · exact fun a ha => (h.1 a).2 1 (by
        simp [shiftedResidualUpper, simultaneousCapUpper, ha, (show ¬ X.Thin a from not_lt_of_ge ha.1)])
  · rintro ⟨hl, ht, hm, hd⟩
    refine ⟨fun a => ⟨hl a, fun u hu => ?_⟩, hd⟩
    unfold shiftedResidualUpper simultaneousCapUpper at hu
    split_ifs at hu with h k
    · exact (ht a h).trans_eq (Option.some.inj hu)
    · exact (hm a k).trans_eq (Option.some.inj hu)

/-- Every completion of the fixed residual is captured by these two tests. -/
theorem path_iff (h : ShiftedResidualFeasible X ν)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    CarrierPathFeasible X P (fun a => ν a + P.flow a) ↔
      (∀ a, ν a < X.undiscountedLower a → P.flow a = 1) ∧
      (∀ a, X.Thin a → ν a = 1 → P.flow a = 0) := by
  obtain ⟨hl, ht, hm, hd⟩ := (shifted_iff X ν).mp h
  constructor
  · intro hp
    constructor
    · intro a ha
      have := hp.lower a
      have h1 := P.flow_le_one a
      omega
    · intro a ha hn
      have := hp.thin_cap a ha
      have h0 := P.flow_nonneg a
      omega
  · rintro ⟨hf, hb⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a => add_nonneg ((le_max_right _ _).trans (hl a)) (P.flow_nonneg a)
    · intro a
      have := hl a
      have h0 := P.flow_nonneg a
      have h1 := hf a
      omega
    · exact fun a => le_add_of_nonneg_left ((le_max_right _ _).trans (hl a))
    · intro a ha
      have := ht a ha
      have h1 := P.flow_le_one a
      have h2 := hb a ha
      omega
    · exact fun a ha => add_le_add_left (hm a ha) _
    · intro v
      rw [div_pointwise_add, hd, P.div_flow]
      unfold absorbedSupply lowerSupply endpointBalance
      split_ifs <;> omega

omit [Fintype A] [DecidableEq A] in
theorem lower_eq_pair (hq : I.q = 1) (v : V) :
    lowerSupply tail head I v = endpointBalance I.source (I.terminal 0) 1 v +
      endpointBalance I.source (I.terminal 1) 1 v := by
  unfold lowerSupply endpointBalance
  rw [hq]
  split_ifs <;> omega

namespace Sample

variable (G : Sample V A)

abbrev Blue := DirectedPath G.tail G.head G.s (G.t 0) × DirectedPath G.tail G.head G.s (G.t 1)

abbrev Raw (A : Type*) := List A × List A

def pairs := (G.tab (G.t 0)).product (G.tab (G.t 1))

def pack (p : G.Blue) : Raw A := (p.1.arcs, p.2.arcs)

def pairLoad (p : G.Blue) (a : A) : ℤ := p.1.flow a + p.2.flow a

def vector (l : Raw A) (a : A) : ℤ := bit l.1 a + bit l.2 a

def shifted (l : Raw A) : Bool :=
  G.rules.active.all (fun a => decide (max (G.rules.lower a - 1) 0 ≤ vector l a)) &&
  G.rules.thin.all (fun a => decide (vector l a ≤ 1)) &&
  G.rules.mid.all (fun a => decide (vector l a ≤ 1))

def forced (ν : A → ℤ) := G.arcs.filter (fun a => decide (ν a < G.rules.lower a))

def blocked (ν : A → ℤ) := G.rules.thin.filter (fun a => decide (ν a = 1))

def canFinish (ν : A → ℤ) : Bool :=
  (G.tab (G.t 2)).any (fun r =>
    (G.forced ν).all (fun a => decide (bit r a = 1)) &&
    (G.blocked ν).all (fun a => decide (bit r a = 0)))

variable {G}

omit [Fintype A] [DecidableEq V] in
theorem vector_pack (p : G.Blue) : vector (G.pack p) = G.pairLoad p := by
  funext a
  simp only [vector, pack, pairLoad, bit_eq]

omit [Fintype A] [DecidableEq A] [DecidableEq V] in
theorem pack_injective : Function.Injective G.pack :=
  fun _ _ he => Prod.ext (DirectedPath.ext (congrArg Prod.fst he))
    (DirectedPath.ext (congrArg Prod.snd he))

namespace Sound

variable [Fintype V] (h : G.Sound)

omit [Fintype V] [DecidableEq A] in
theorem pairs_nodup (h : G.Sound) : G.pairs.Nodup :=
  (h.table.nodup 0).product (h.table.nodup 1)

omit [Fintype V] [DecidableEq A] in
theorem mem_pairs (h : G.Sound) (p : G.Blue) : G.pack p ∈ G.pairs :=
  List.mem_product.mpr ⟨h.table.complete p.1, h.table.complete p.2⟩

omit [Fintype V] [DecidableEq A] in
theorem decode_pair (h : G.Sound) {l : Raw A} (hl : l ∈ G.pairs) :
    ∃ p, G.pack p = l := by
  obtain ⟨h1, h2⟩ := List.mem_product.mp hl
  obtain ⟨p, hp⟩ := h.table.path (i := 0) h1
  obtain ⟨q, hq⟩ := h.table.path (i := 1) h2
  exact ⟨⟨p, q⟩, Prod.ext hp hq⟩

omit [Fintype V] in
theorem shifted_eq (h : G.Sound) (p : G.Blue) :
    G.shifted (G.pack p) = true ↔ ShiftedResidualFeasible h.X (G.pairLoad p) := by
  rw [shifted_iff, h.lower_eq, h.thin_eq, h.mid_eq]
  simp only [shifted, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, vector_pack,
    Rules.T, Rules.M]
  constructor
  · rintro ⟨⟨hl, ht⟩, hm⟩
    refine ⟨?_, ht, hm, ?_⟩
    · intro a
      by_cases ha : a ∈ G.rules.active
      · exact hl a ha
      · exact (max_eq_right (by have := h.covers a ha; omega)).le.trans
          (add_nonneg (p.1.flow_nonneg a) (p.2.flow_nonneg a))
    · intro v
      unfold pairLoad
      rw [div_pointwise_add, p.1.div_flow, p.2.div_flow, lower_eq_pair h.q_one]
      rfl
  · rintro ⟨hl, ht, hm, _⟩
    exact ⟨⟨fun a _ => hl a, ht⟩, hm⟩

theorem all_pairs (h : G.Sound) (hs : ShiftedResidualFeasible h.X ν) :
    ∃ p : G.Blue, G.pairLoad p = ν := by
  obtain ⟨hl, _, _, hd⟩ := (shifted_iff h.X ν).mp hs
  obtain ⟨p, q, he⟩ := two_paths G.tail G.head h.dag (h.ne 0) (h.ne 1)
    (fun a => (le_max_right _ _).trans (hl a))
    (fun v => (hd v).trans (lower_eq_pair h.q_one v))
  exact ⟨⟨p,q⟩, funext he⟩

omit [Fintype V] in
theorem forced_eq (h : G.Sound) (ν : A → ℤ) (a : A) :
    a ∈ G.forced ν ↔ ν a < h.X.undiscountedLower a := by
  simp [forced, h.all, h.lower_eq]

omit [Fintype V] [DecidableEq A] in
theorem blocked_eq (h : G.Sound) (ν : A → ℤ) (a : A) :
    a ∈ G.blocked ν ↔ h.X.Thin a ∧ ν a = 1 := by
  simp [blocked, h.thin_eq, Rules.T]

omit [Fintype V] in
theorem forced_card (h : G.Sound) (ν : A → ℤ) :
    forcedCount h.X ν = (G.forced ν).length :=
  card_of_exact _ _ (h.nodup.filter _) (h.forced_eq ν)

omit [Fintype V] in
theorem completion_eq (h : G.Sound) (hs : ShiftedResidualFeasible h.X ν) :
    G.canFinish ν = true ↔ Completes h.X ν := by
  simp only [canFinish, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, h.forced_eq, h.blocked_eq]
  constructor
  · rintro ⟨l, hl, hf, hb⟩
    obtain ⟨p, rfl⟩ := h.table.path (i := 2) hl
    simp only [bit_eq] at hf hb
    exact ⟨p, (path_iff _ _ hs _).mpr ⟨hf, fun a ht he => hb a ⟨ht, he⟩⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hf, hb⟩ := (path_iff _ _ hs _).mp hp
    refine ⟨p.arcs, h.table.complete p, ?_, ?_⟩ <;> simp only [bit_eq]
    · exact hf
    · exact fun a h => hb a h.1 h.2

end Sound

end Sample

end Msverify.K3.Q2.Selectors
