/-
Exhaust all distinct CAP-M1 carriers, together with the subset that admit
at least one red label. The censuses count vectors, never decompositions.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Selectors

open Crossing JointFractional Foundation FixedCarrier

variable {V A : Type*} {tail head : A → V} [Fintype A] [DecidableEq V] [DecidableEq A]
  {I : K3Instance tail head}

/-- The exact vector predicate of the absorbed CAP-M1 system. -/
def Cap (X : K3FractionalFlow tail head I) (N : A → ℤ) : Prop :=
  ∃ C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2, C.carrier = N

def Label (X : K3FractionalFlow tail head I) (N : A → ℤ) : Prop :=
  ∃ P, CarrierPathFeasible X P N

variable [Fintype V]

theorem Cap.label_iff_fractional {X : K3FractionalFlow tail head I} {N : A → ℤ}
    (h : Cap X N) : Label X N ↔ FractionallyLabelable X N := by
  obtain ⟨C, rfl⟩ := h
  exact (fractionallyLabelable_iff_exists_carrierPath X C).symm

/-- A finite list giving exactly the solutions, with no repetition, certifies
the cardinality of the mathematical solution type. -/
theorem card_of_exact {α : Type*} (P : α → Prop) (l : List α) (hn : l.Nodup)
    (h : ∀ x, x ∈ l ↔ P x) : Nat.card {x // P x} = l.length := by
  classical
  let f : {x // P x} → ↥l.toFinset :=
    fun x => ⟨x.val, List.mem_toFinset.mpr ((h x.val).mpr x.property)⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (congrArg (fun z : ↥l.toFinset => z.val) he)
    · intro y
      exact ⟨⟨y.val, (h y.val).mp (List.mem_toFinset.mp y.property)⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hn]

namespace Sample

variable (G : Sample V A)

/-- The key records all arc loads, in the given order. -/
def key (N : A → ℤ) := G.arcs.map N

def load (l : Triple A) (a : A) : ℤ := bit l.1 a + bit l.2.1 a + bit l.2.2 a

def capTest (l : Triple A) : Bool :=
  let z := G.rules.test l
  z.lower && z.thin && G.rules.mid.all (fun a => decide (load l a ≤ 2))

def keys (test : Triple A → Bool) : List (List ℤ) :=
  (((routes G.tab G.t).filter test).map (fun l => G.key (load l))).dedup

def caps := G.keys G.capTest

def labels := G.keys (fun l => (G.rules.test l).good)

/-- Separate concrete inputs for the two deduplicated lists. -/
structure Inventory (A : Type*) where
  vectors : List (A → ℤ)
  labelled : List (List ℤ)

structure Complete (w : Inventory A) : Prop where
  cap : G.caps = w.vectors.map G.key
  good : G.labels = w.labelled

variable {G} {w : Inventory A}

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem load_encode {s : V} {t : Fin 3 → V} (p : Routing tail head s t) :
    load (encode p) = pathLoad p := by
  funext a
  simp only [load, encode, bit_eq, pathLoad]

namespace Sound

omit [Fintype V] [DecidableEq A] in
theorem key_inj (h : G.Sound) : Function.Injective G.key := by
  intro x y he
  exact funext (fun a => List.map_inj_left.mp he a (h.all a))

omit [Fintype V] in
theorem keys_iff (h : G.Sound) (test : Triple A → Bool) (N : A → ℤ) :
    G.key N ∈ G.keys test ↔ ∃ p : Routing G.tail G.head G.s G.t,
      pathLoad p = N ∧ test (encode p) = true := by
  rw [keys, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l, hl, hkey⟩
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hl
    obtain ⟨p, rfl⟩ := h.table.decode hm
    rw [load_encode] at hkey
    exact ⟨p, h.key_inj hkey, ht⟩
  · rintro ⟨p, rfl, ht⟩
    exact ⟨encode p, List.mem_filter.mpr ⟨h.table.mem_routes p, ht⟩, by rw [load_encode]⟩

omit [Fintype V] in
theorem capTest_iff (h : G.Sound) (p : Routing G.tail G.head G.s G.t) :
    G.capTest (encode p) = true ↔ Cap h.X (pathLoad p) := by
  obtain ⟨hl, _, ht⟩ := Rules.test_correct (r := G.rules) h.covers p
  simp only [capTest, Bool.and_eq_true, hl, ht, List.all_eq_true,
    decide_eq_true_eq, load_encode]
  constructor
  · rintro ⟨⟨hlo, hthin⟩, hmid⟩
    have hn (a : A) : 0 ≤ pathLoad p a :=
      add_nonneg (add_nonneg ((p 0).flow_nonneg a) ((p 1).flow_nonneg a)) ((p 2).flow_nonneg a)
    refine ⟨⟨pathLoad p, hn, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [h.lower_eq]
      exact hlo
    · rw [h.thin_eq]
      exact hthin
    · rw [h.mid_eq]
      exact hmid
    · intro v
      rw [div_pathLoad, absorbed_eq_all h.q_one]
      rfl
  · rintro ⟨C, hc⟩
    have hlow := C.lower
    have hthin := C.thin_cap
    have hmid := C.mid_cap
    rw [h.lower_eq, hc] at hlow
    rw [h.thin_eq, hc] at hthin
    rw [h.mid_eq, hc] at hmid
    exact ⟨⟨hlow, hthin⟩, hmid⟩

theorem mem_caps (h : G.Sound) (N : A → ℤ) : G.key N ∈ G.caps ↔ Cap h.X N := by
  rw [caps, h.keys_iff]
  constructor
  · rintro ⟨p, rfl, hp⟩
    exact (h.capTest_iff p).mp hp
  · intro hN
    obtain ⟨C, hc⟩ := hN
    obtain ⟨p, hp⟩ := three_paths h.dag h.ne C.nonneg
      (fun v => (C.divergence v).trans (absorbed_eq_all h.q_one v))
    exact ⟨p, hp.trans hc, (h.capTest_iff p).mpr ⟨C, hp.symm⟩⟩

theorem mem_labels (h : G.Sound) (N : A → ℤ) : G.key N ∈ G.labels ↔ Label h.X N := by
  rw [labels, h.keys_iff]
  constructor
  · rintro ⟨p, hp, hg⟩
    exact ⟨p 2, (h.carrier_iff N _).mpr
      ⟨p, rfl, hp, (Rules.good_iff (r := G.rules) h.covers p).mp hg⟩⟩
  · rintro ⟨P, hP⟩
    obtain ⟨p, _, hp, hg⟩ := (h.carrier_iff N P).mp hP
    exact ⟨p, hp, (Rules.good_iff (r := G.rules) h.covers p).mpr hg⟩

end Sound

namespace Complete

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem nodup (hc : G.Complete w) : w.vectors.Nodup := by
  apply List.Nodup.of_map G.key
  rw [← hc.cap]
  exact List.nodup_dedup _

theorem mem_vectors (hc : G.Complete w) (h : G.Sound) (N : A → ℤ) :
    N ∈ w.vectors ↔ Cap h.X N := by
  rw [← h.mem_caps, hc.cap, List.mem_map]
  exact ⟨fun hN => ⟨N, hN, rfl⟩, fun ⟨n, hn, he⟩ => h.key_inj he ▸ hn⟩

theorem mem_good (hc : G.Complete w) (h : G.Sound) (N : A → ℤ) :
    G.key N ∈ w.labelled ↔ Label h.X N := by
  rw [← hc.good, h.mem_labels]

theorem cardinality (hc : G.Complete w) (h : G.Sound) :
    Nat.card {N // Cap h.X N} = w.vectors.length :=
  card_of_exact _ _ hc.nodup (hc.mem_vectors h)

theorem count (hc : G.Complete w) (h : G.Sound) (P : (A → ℤ) → Prop)
    (p : (A → ℤ) → Bool) (he : ∀ N, Cap h.X N → (p N = true ↔ P N)) :
    Nat.card {N // Cap h.X N ∧ P N} = w.vectors.countP p := by
  rw [List.countP_eq_length_filter]
  refine card_of_exact _ _ (hc.nodup.filter _) (fun N => ?_)
  rw [List.mem_filter, hc.mem_vectors h]
  exact and_congr_right (he N)

end Complete

end Sample

end Msverify.K3.Q2.Selectors
