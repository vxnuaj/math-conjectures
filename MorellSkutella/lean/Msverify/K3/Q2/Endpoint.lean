/-
Fixed-carrier labelability by a single support endpoint, with an explicit
cut when it fails. See Endpoint.md for the proof and precise scope.
-/
import Msverify.K3.Q2.JointFractional
import Msverify.K3.Q2.FixedCarrier
import Msverify.K3.Q2.ProjectionCuts
import Msverify.K3.Q2.LowerThreeAnchor
import Msverify.EstablishedBounds.GraphOverlap

namespace Msverify.K3.Q2.Endpoint

open JointFractional

variable {V A : Type*}

/-- Only the aggregate balances, nonnegativity and the mid cap enter
this characterization. Additional rows on the fixed carrier survive. -/
structure Carrier [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (M : A → Prop) (N : A → ℤ) : Prop where
  dag : IsRankedDAG tail head
  terminals : ∀ i, t i ≠ s
  nonneg : ∀ a, 0 ≤ N a
  mid : ∀ a, M a → N a ≤ 2
  balance : ∀ v, div tail head N v = allBalance s t v

/-- Support reachability permits a zero-length connector. -/
def Reach (tail head : A → V) (N : A → ℤ) (u v : V) : Prop :=
  Relation.ReflTransGen (PositiveAdj tail head N) u v

def Before (tail head : A → V) (N : A → ℤ) (a b : A) : Prop :=
  Reach tail head N (head a) (tail b)

def Doubled (M : A → Prop) (N : A → ℤ) (a : A) : Prop :=
  M a ∧ N a = 2

def Last (tail head : A → V) (N : A → ℤ) (D : A → Prop) (b : A) : Prop :=
  D b ∧ ∀ a, D a → a ≠ b → Before tail head N a b

def Labelable [DecidableEq A] (tail head : A → V) (s : V) (t : Fin 3 → V)
    (M : A → Prop) (N : A → ℤ) : Prop :=
  ∃ p : DirectedPath tail head s (t 2),
    (∀ a, p.flow a ≤ N a) ∧ (∀ a, M a → N a ≤ 1 + p.flow a)

/-- A cut has an obstruction when the indicated doubled mid exit carries
all its outward load and no carrier load enters. -/
structure BadCut [Fintype A] [DecidableEq V] [DecidableEq A] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (M : A → Prop) (N : A → ℤ) (a : A) (S : Finset V) : Prop where
  src : s ∈ S
  first : t 0 ∉ S
  second : t 1 ∉ S
  third : t 2 ∈ S
  doubled : Doubled M N a
  exit : a ∈ outCut tail head S
  others : ∑ b ∈ (outCut tail head S).erase a, N b = 0
  entering : ∑ b ∈ inCut tail head S, N b = 0

/-- All positive-load entering arcs are excluded. -/
def Closed (tail head : A → V) (N : A → ℤ) (S : Finset V) : Prop :=
  ∀ a, 0 < N a → head a ∈ S → tail a ∈ S

/-- Complement of the support-successor region of a vertex. -/
noncomputable def outside [Fintype V] (tail head : A → V) (N : A → ℤ)
    (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ¬ Reach tail head N u v

variable {tail head : A → V} {s : V} {t : Fin 3 → V} {M : A → Prop} {N : A → ℤ}
variable {a b c : A} {u v : V} {S : Finset V}

theorem step (ha : 0 < N a) : Reach tail head N (tail a) (head a) :=
  Relation.ReflTransGen.single ⟨a, rfl, rfl, ha⟩

theorem Before.trans (hab : Before tail head N a b) (hbc : Before tail head N b c)
    (hb : 0 < N b) : Before tail head N a c :=
  Relation.ReflTransGen.trans hab
    (Relation.ReflTransGen.trans (step hb) hbc)

theorem rank_mono (r : V → ℕ) (hr : ∀ a, r (tail a) < r (head a))
    (h : Reach tail head N u v) : r u ≤ r v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih =>
    obtain ⟨e, rfl, rfl, _⟩ := hadj
    exact le_trans ih (hr e).le

theorem before_irrefl (hdag : IsRankedDAG tail head) (N : A → ℤ) (a : A) :
    ¬ Before tail head N a a := by
  obtain ⟨r, hr⟩ := hdag
  exact fun h => (not_lt.mpr (rank_mono r hr h)) (hr a)

variable [DecidableEq V]

theorem Closed.inter (h : Closed tail head N S) {S' : Finset V}
    (h' : Closed tail head N S') : Closed tail head N (S ∩ S') := by
  intro e hpos hx
  exact Finset.mem_inter.mpr ⟨h e hpos (Finset.mem_inter.mp hx).1,
    h' e hpos (Finset.mem_inter.mp hx).2⟩

omit [DecidableEq V] in
theorem Closed.back (h : Closed tail head N S)
    (hreach : Reach tail head N u v) (hv : v ∈ S) : u ∈ S := by
  induction hreach with
  | refl => exact hv
  | tail _ hadj ih =>
    obtain ⟨e, rfl, rfl, he⟩ := hadj
    exact ih (h e he hv)

variable [Fintype V]

omit [DecidableEq V] in
theorem mem_outside : v ∈ outside tail head N u ↔ ¬ Reach tail head N u v := by
  classical
  simp [outside]

omit [DecidableEq V] in
theorem not_self_outside : u ∉ outside tail head N u :=
  fun h => mem_outside.mp h Relation.ReflTransGen.refl

omit [DecidableEq V] in
theorem closed_outside : Closed tail head N (outside tail head N u) := by
  intro e hpos hx
  apply mem_outside.mpr
  intro h
  exact mem_outside.mp hx (Relation.ReflTransGen.trans h (step hpos))

variable [Fintype A]

omit [Fintype V] in
theorem Closed.in_zero (h : Closed tail head N S) (hn : ∀ a, 0 ≤ N a) :
    ∑ a ∈ inCut tail head S, N a = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have hm := (Finset.mem_filter.mp he).2
  exact le_antisymm (le_of_not_gt (fun hp => hm.1 (h e hp hm.2))) (hn e)

omit [Fintype V] in
theorem closed_of_in_zero (hn : ∀ a, 0 ≤ N a) (hz : ∑ a ∈ inCut tail head S, N a = 0) :
    Closed tail head N S := by
  intro e he hx
  by_contra hbad
  have hem : e ∈ inCut tail head S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, hx⟩
  exact he.not_ge ((Finset.single_le_sum (f := N) (fun a _ => hn a) hem).trans_eq hz)

omit [Fintype V] in
theorem Carrier.cut (C : Carrier tail head s t M N) (S : Finset V) :
    (∑ a ∈ outCut tail head S, N a) - (∑ a ∈ inCut tail head S, N a) =
      (if s ∈ S then (3 : ℤ) else 0) - (if t 0 ∈ S then 1 else 0) -
        (if t 1 ∈ S then 1 else 0) - (if t 2 ∈ S then 1 else 0) := by
  rw [← crossing_identity]
  simp only [C.balance, allBalance, Finset.sum_add_distrib, sum_endpointBalance]
  by_cases hs : s ∈ S <;> simp only [hs, ↓reduceIte] <;> ring

omit [Fintype V] in
theorem Carrier.exit_le_three (C : Carrier tail head s t M N)
    (hc : Closed tail head N S) : ∑ e ∈ outCut tail head S, N e ≤ 3 := by
  have h := C.cut S
  rw [hc.in_zero C.nonneg] at h
  split_ifs at h <;> omega

theorem exit_outside (hdag : IsRankedDAG tail head) (N : A → ℤ) (a : A) :
    a ∈ outCut tail head (outside tail head N (head a)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    mem_outside.mpr (before_irrefl hdag N a), not_self_outside⟩

theorem Carrier.load_le_three (C : Carrier tail head s t M N) (a : A) :
    N a ≤ 3 :=
  (Finset.single_le_sum (f := N) (fun e _ => C.nonneg e) (exit_outside C.dag N a)).trans
    (C.exit_le_three closed_outside)

variable [DecidableEq A]

omit [DecidableEq A] in
theorem incomparable_cut (hdag : IsRankedDAG tail head)
    (hn : ¬ Before tail head N a b ∧ ¬ Before tail head N b a) :
    ∃ S, Closed tail head N S ∧ a ∈ outCut tail head S ∧ b ∈ outCut tail head S := by
  let U := outside tail head N (head a)
  let W := outside tail head N (head b)
  have hc : Closed tail head N (U ∩ W) := Closed.inter closed_outside closed_outside
  have ha : a ∈ outCut tail head (U ∩ W) := by
    obtain ⟨hu, hnu⟩ := (Finset.mem_filter.mp (exit_outside hdag N a)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨hu, mem_outside.mpr hn.2⟩, fun h => hnu (Finset.mem_inter.mp h).1⟩
  have hb : b ∈ outCut tail head (U ∩ W) := by
    obtain ⟨hw, hnw⟩ := (Finset.mem_filter.mp (exit_outside hdag N b)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨mem_outside.mpr hn.1, hw⟩, fun h => hnw (Finset.mem_inter.mp h).2⟩
  exact ⟨_, hc, ha, hb⟩

/-- Two distinct support arcs carrying more than three units between
them are comparable. The proof takes the complement of the union of the
two successor regions, so every connector lies in the actual support. -/
theorem Carrier.comparable (C : Carrier tail head s t M N)
    (hne : a ≠ b) (hab : 3 < N a + N b) :
    Before tail head N a b ∨ Before tail head N b a := by
  by_contra! hn
  obtain ⟨S, hc, ha, hb⟩ := incomparable_cut C.dag hn
  have hsub : ({a, b} : Finset A) ⊆ outCut tail head S := by
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg (f := N) hsub
    (fun e _ _ => C.nonneg e)).trans (C.exit_le_three hc)
  rw [Finset.sum_pair hne] at hle
  exact hab.not_ge hle

/-- On any set of arcs with load at least two, support precedence is
irreflexive, transitive and total between distinct members. -/
theorem Carrier.chain (C : Carrier tail head s t M N) {D : A → Prop}
    (hD : ∀ a, D a → 2 ≤ N a) :
    (∀ a, D a → ¬ Before tail head N a a) ∧
    (∀ a b c, D a → D b → D c →
      Before tail head N a b → Before tail head N b c → Before tail head N a c) ∧
    (∀ a b, D a → D b → a ≠ b → Before tail head N a b ∨ Before tail head N b a) := by
  refine ⟨fun e _ => before_irrefl C.dag N e, ?_, ?_⟩
  · intro i j k _ hj _ hij hjk
    exact hij.trans hjk (lt_of_lt_of_le (by decide) (hD j hj))
  · intro i j hi hj hij
    exact C.comparable hij (by have := hD i hi; have := hD j hj; omega)

/-- Both the doubled mids and the load-three anchors are examples of
sets with a unique last member whenever nonempty. -/
theorem Carrier.last (C : Carrier tail head s t M N) {D : A → Prop}
    (hD : ∀ a, D a → 2 ≤ N a) (hex : ∃ a, D a) :
    ∃! b, Last tail head N D b := by
  classical
  obtain ⟨r, hr⟩ := C.dag
  let E := Finset.univ.filter D
  obtain ⟨e, he⟩ := hex
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image E (fun j => r (tail j))
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hbD : D b := (Finset.mem_filter.mp hb).2
  have hl : Last tail head N D b := by
    refine ⟨hbD, ?_⟩
    intro a ha hab
    rcases (C.chain hD).2.2 a b ha hbD hab with h | h
    · exact h
    · have hlt := lt_of_lt_of_le (hr b) (rank_mono r hr h)
      exact (hlt.not_ge (hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))).elim
  refine ⟨b, hl, ?_⟩
  intro a hla
  by_contra hab
  have ha := hl.2 a hla.1 hab
  have hb' := hla.2 b hbD (Ne.symm hab)
  exact before_irrefl C.dag N a (ha.trans hb' (lt_of_lt_of_le (by decide) (hD b hbD)))

theorem Carrier.last_doubled (C : Carrier tail head s t M N)
    (hex : ∃ a, Doubled M N a) :
    ∃! b, Last tail head N (Doubled M N) b :=
  C.last (fun _ h => h.2.ge) hex

theorem Carrier.last_anchor (C : Carrier tail head s t M N)
    (hex : ∃ a, N a = 3) :
    ∃! b, Last tail head N (fun a => N a = 3) b :=
  C.last (fun _ h => by omega) hex

omit [Fintype A] [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem Last.reach_iff (hb : Last tail head N (Doubled M N) b) (v : V) :
    (∀ a, Doubled M N a → Reach tail head N (head a) v) ↔
      Reach tail head N (head b) v := by
  constructor
  · exact fun h => h b hb.1
  · intro h a ha
    by_cases heq : a = b
    · exact heq.symm ▸ h
    · have hpos : 0 < N b := by rw [hb.1.2]; decide
      exact Relation.ReflTransGen.trans (hb.2 a ha heq)
        (Relation.ReflTransGen.trans (step hpos) h)

omit [Fintype A] [Fintype V] [DecidableEq V] in
/-- Each decomposition of a carrier loads an anchor on all three paths. -/
theorem anchor_used_by_all {p : Routing tail head s t}
    (hp : pathLoad p = N) (ha : N a = 3) (i : Fin 3) : a ∈ (p i).arcs := by
  rw [← hp, pathLoad] at ha
  have h₀ := (p 0).flow_eq_zero_or_one a
  have h₁ := (p 1).flow_eq_zero_or_one a
  have h₂ := (p 2).flow_eq_zero_or_one a
  rw [← (p i).flow_eq_one_iff_mem]
  fin_cases i <;> simp <;> omega

omit [DecidableEq A] in
/-- A load-three arc is necessarily upstream of the red destination. -/
theorem Carrier.anchor_reaches (C : Carrier tail head s t M N) (ha : N a = 3) :
    Reach tail head N (head a) (t 2) := by
  by_contra hn
  let S := outside tail head N (head a)
  have ht : t 2 ∈ S := mem_outside.mpr hn
  have hcut := C.cut S
  have hc : Closed tail head N S := closed_outside
  rw [hc.in_zero C.nonneg, if_pos ht] at hcut
  have hle := Finset.single_le_sum (f := N) (fun e _ => C.nonneg e) (exit_outside C.dag N a)
  change N a ≤ ∑ e ∈ outCut tail head S, N e at hle
  split_ifs at hcut <;> omega

/-- An endpoint obstruction can occur only after every load-three arc. -/
theorem Carrier.after_all_anchors (C : Carrier tail head s t M N)
    (hb : Doubled M N b) (hbad : ¬ Reach tail head N (head b) (t 2))
    (ha : N a = 3) : Before tail head N a b := by
  have hb2 := hb.2
  have hne : a ≠ b := by intro h; subst a; omega
  rcases C.comparable hne (by omega) with h | h
  · exact h
  · have ha0 : 0 < N a := by omega
    exact (hbad (Relation.ReflTransGen.trans h
      (Relation.ReflTransGen.trans (step ha0) (C.anchor_reaches ha)))).elim

/-- The canonical obstruction cut is determined by the support successor
region of the failed head. Its terminal placement follows from balance. -/
theorem Carrier.badCut (C : Carrier tail head s t M N)
    (ha : Doubled M N a) (hbad : ¬ Reach tail head N (head a) (t 2)) :
    BadCut tail head s t M N a (outside tail head N (head a)) := by
  let S := outside tail head N (head a)
  have ht : t 2 ∈ S := mem_outside.mpr hbad
  have hc : Closed tail head N S := closed_outside
  have hzero := hc.in_zero C.nonneg
  have hcut := C.cut S
  have haout : a ∈ outCut tail head S := exit_outside C.dag N a
  rw [← Finset.sum_erase_add _ _ haout, ha.2, hzero, if_pos ht] at hcut
  have hnn : 0 ≤ ∑ e ∈ (outCut tail head S).erase a, N e :=
    Finset.sum_nonneg fun e _ => C.nonneg e
  have hforced : s ∈ S ∧ t 0 ∉ S ∧ t 1 ∉ S ∧
      ∑ e ∈ (outCut tail head S).erase a, N e = 0 := by
    split_ifs at hcut <;> first | omega | exact ⟨by assumption, by assumption, by assumption, by omega⟩
  exact ⟨hforced.1, hforced.2.1, hforced.2.2.1, ht, ha, haout, hforced.2.2.2, hzero⟩

omit [Fintype V] in
theorem BadCut.fails (h : BadCut tail head s t M N a S) (hn : ∀ e, 0 ≤ N e) :
    ¬ Reach tail head N (head a) (t 2) := by
  intro hr
  exact (Finset.mem_filter.mp h.exit).2.2 ((closed_of_in_zero hn h.entering).back hr h.third)

theorem Carrier.failure_iff_cut (C : Carrier tail head s t M N)
    (ha : Doubled M N a) :
    ¬ Reach tail head N (head a) (t 2) ↔ ∃ S, BadCut tail head s t M N a S :=
  ⟨fun h => ⟨_, C.badCut ha h⟩, fun ⟨_, h⟩ => h.fails C.nonneg⟩

/-! ## Labelability and the graph cut family -/

/-- Combined supply of the blue unit flows. -/
def blue (s : V) (t : Fin 3 → V) (v : V) : ℤ :=
  endpointBalance s (t 0) 1 v + endpointBalance s (t 1) 1 v

/-- Capacity available to the two blue labels after projecting away red. -/
noncomputable def cap (M : A → Prop) (N : A → ℤ) (a : A) : ℤ := by
  classical
  exact if M a then min (N a) 1 else N a

noncomputable def mids (M : A → Prop) (E : Finset A) : Finset A := by
  classical
  exact E.filter M

/-- Every blue cut is covered by the available capacity. -/
def CutRows (tail head : A → V) (s : V) (t : Fin 3 → V) (M : A → Prop) (N : A → ℤ) : Prop :=
  ∀ S : Finset V, (∑ v ∈ S, blue s t v) ≤ ∑ e ∈ outCut tail head S, cap M N e

/-- All choices of a subset of the mid exits linearize the capacity sum. -/
def LinearRows (tail head : A → V) (s : V) (t : Fin 3 → V) (M : A → Prop) (N : A → ℤ) : Prop :=
  ∀ S : Finset V, ∀ D ⊆ mids M (outCut tail head S),
    (∑ v ∈ S, blue s t v) ≤ (∑ e ∈ outCut tail head S \ D, N e) + (D.card : ℤ)

/-- Only this terminal placement can obstruct the projected system. -/
def SpecialRows (tail head : A → V) (s : V) (t : Fin 3 → V) (M : A → Prop) (N : A → ℤ) : Prop :=
  ∀ S : Finset V, s ∈ S → t 0 ∉ S → t 1 ∉ S → t 2 ∈ S →
    ∀ a ∈ mids M (outCut tail head S), 1 ≤ ∑ b ∈ (outCut tail head S).erase a, N b

omit [Fintype V] [DecidableEq A] in
theorem Carrier.cap_nonneg (C : Carrier tail head s t M N) (e : A) :
    0 ≤ cap M N e := by
  unfold cap
  split_ifs <;> simp [C.nonneg]

theorem Carrier.labelable_iff_blue (C : Carrier tail head s t M N) :
    Labelable tail head s t M N ↔
      ∃ g : A → ℤ, (∀ e, 0 ≤ g e ∧ g e ≤ cap M N e) ∧
        ∀ v, div tail head g v = blue s t v := by
  constructor
  · rintro ⟨p, hp, hm⟩
    refine ⟨subtractPath tail head N p, ?_, ?_⟩
    · intro e
      refine ⟨sub_nonneg.mpr (hp e), ?_⟩
      have hnonneg := p.flow_nonneg e
      unfold subtractPath cap
      split_ifs with h
      · exact le_min (by omega) (by have := hm e h; omega)
      · omega
    · intro v
      rw [div_subtractPath, C.balance, allBalance, blue, add_sub_cancel_right]
  · rintro ⟨g, hg, hb⟩
    let r := fun e => N e - g e
    have hr : ∀ e, 0 ≤ r e := by
      intro e
      apply sub_nonneg.mpr
      apply (hg e).2.trans
      unfold cap
      split_ifs <;> simp
    have hd : ∀ v, div tail head r v = endpointBalance s (t 2) 1 v := by
      intro v
      have hsub : div tail head r v = div tail head N v - div tail head g v := by
        unfold r div
        simp_rw [Finset.sum_sub_distrib]
        ring
      rw [hsub, C.balance, hb, allBalance, blue]
      ring
    obtain ⟨p, hp⟩ :=
      exists_directedPath_eq_integerUnitFlow tail head (C.terminals 2) C.dag r hr hd
    refine ⟨p, ?_, ?_⟩
    · intro e
      rw [← hp e]
      exact sub_le_self _ (hg e).1
    · intro e he
      have h := (hg e).2
      simp only [cap, he, ↓reduceIte] at h
      have h1 := h.trans (min_le_right _ _)
      rw [← hp e]
      unfold r
      omega

theorem Carrier.labelable_iff_cuts (C : Carrier tail head s t M N) :
    Labelable tail head s t M N ↔ CutRows tail head s t M N := by
  rw [C.labelable_iff_blue]
  constructor
  · rintro ⟨g, hg, hb⟩ S
    have hcut := crossing_identity tail head g S
    simp_rw [hb] at hcut
    rw [hcut]
    exact (sub_le_self _ (Finset.sum_nonneg fun e _ => (hg e).1)).trans
      (Finset.sum_le_sum fun e _ => (hg e).2)
  · intro h
    have hsum : ∑ v, blue s t v = 0 := by
      simp [blue, Finset.sum_add_distrib, sum_endpointBalance]
    apply boundedTransshipment_of_cut tail head (lower := fun _ => 0) C.cap_nonneg hsum
    intro S
    simpa using h S

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem mem_mids {E : Finset A} : a ∈ mids M E ↔ a ∈ E ∧ M a := by
  classical
  exact Finset.mem_filter

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem cap_linear (E : Finset A) (z : ℤ) :
    z ≤ (∑ e ∈ E, cap M N e) ↔
    ∀ D ⊆ mids M E, z ≤ (∑ e ∈ E \ D, N e) + (D.card : ℤ) := by
  classical
  have hsub : mids M E ⊆ E := fun _ h => (mem_mids.mp h).1
  constructor
  · intro h D hD
    rw [← Finset.sum_sdiff (hD.trans hsub) (f := cap M N)] at h
    apply h.trans
    apply add_le_add
    · apply Finset.sum_le_sum
      intro e _
      unfold cap
      split_ifs <;> simp
    · calc
        _ ≤ ∑ _e ∈ D, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro e he
          simp [cap, (mem_mids.mp (hD he)).2]
        _ = _ := by simp
  · intro h
    let D := (mids M E).filter (fun e => 1 ≤ N e)
    have hD : D ⊆ mids M E := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff (hD.trans hsub) (f := cap M N)]
    apply (h D hD).trans
    apply add_le_add
    · apply Finset.sum_le_sum
      intro e he
      obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp he
      unfold cap
      split_ifs with hm
      · have hn : ¬ 1 ≤ N e := fun h1 =>
          heD (Finset.mem_filter.mpr ⟨mem_mids.mpr ⟨heE, hm⟩, h1⟩)
        exact le_min le_rfl (by omega)
      · exact le_rfl
    · calc
        (D.card : ℤ) = ∑ _e ∈ D, (1 : ℤ) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro e he
          have hd := Finset.mem_filter.mp he
          simp [cap, (mem_mids.mp hd.1).2, hd.2]

omit [Fintype V] in
theorem cut_iff_linear : CutRows tail head s t M N ↔ LinearRows tail head s t M N := by
  exact forall_congr' fun S => cap_linear (outCut tail head S) _

omit [Fintype V] in
/-- Lift the scalar sixteen-placement lemma to actual cuts of N, using
the exact total balance and the retained mid cap. -/
theorem Carrier.linear_iff_special (C : Carrier tail head s t M N) :
    LinearRows tail head s t M N ↔ SpecialRows tail head s t M N := by
  apply forall_congr'
  intro S
  let E := outCut tail head S
  let B := mids M E
  have hB : B ⊆ E := fun _ h => (mem_mids.mp h).1
  have hn : ∀ e ∈ E, 0 ≤ (N e : ℝ) := fun e _ => by exact_mod_cast C.nonneg e
  have hmn : ∀ e ∈ B, (N e : ℝ) ≤ 2 := by
    intro e he
    exact_mod_cast C.mid e (mem_mids.mp he).2
  have hin : 0 ≤ (↑(∑ e ∈ inCut tail head S, N e) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (s := inCut tail head S) fun e _ => C.nonneg e
  have htot : (∑ e ∈ E, (N e : ℝ)) - (↑(∑ e ∈ inCut tail head S, N e) : ℝ) =
      ProjectionCuts.totalBalance (decide (s ∈ S)) (decide (t 0 ∈ S))
        (decide (t 1 ∈ S)) (decide (t 2 ∈ S)) := by
    unfold E
    rw [← Int.cast_sum, ← Int.cast_sub, C.cut]
    simp [ProjectionCuts.totalBalance]
  have hblue : (↑(∑ v ∈ S, blue s t v) : ℝ) =
      ProjectionCuts.blueBalance (decide (s ∈ S)) (decide (t 0 ∈ S))
        (decide (t 1 ∈ S)) := by
    by_cases hs : s ∈ S <;>
      simp [blue, Finset.sum_add_distrib, sum_endpointBalance,
        ProjectionCuts.blueBalance, hs] <;> ring
  have h := ProjectionCuts.linearized_family_iff_special _ _ _ _ E B
    (fun e => (N e : ℝ)) _ hB hn hin hmn htot
  rw [← hblue] at h
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h
  norm_cast at h

omit [Fintype V] in
theorem Carrier.special_iff_no_bad (C : Carrier tail head s t M N) :
    SpecialRows tail head s t M N ↔ ¬ ∃ a S, BadCut tail head s t M N a S := by
  constructor
  · rintro h ⟨a, S, hb⟩
    have h1 := h S hb.src hb.first hb.second hb.third a
      (mem_mids.mpr ⟨hb.exit, hb.doubled.1⟩)
    rw [hb.others] at h1
    omega
  · intro h S hs h0 h1 h2 a ha
    obtain ⟨he, hm⟩ := mem_mids.mp ha
    have hsum := C.cut S
    rw [if_pos hs, if_neg h0, if_neg h1, if_pos h2, ← Finset.add_sum_erase _ _ he] at hsum
    norm_num at hsum
    have ho : 0 ≤ ∑ e ∈ (outCut tail head S).erase a, N e :=
      Finset.sum_nonneg fun e _ => C.nonneg e
    have hi : 0 ≤ ∑ e ∈ inCut tail head S, N e :=
      Finset.sum_nonneg fun e _ => C.nonneg e
    by_contra hf
    obtain ⟨hd, hz, hi0⟩ :=
      (ProjectionCuts.integral_special_failure_iff _ _ _ ho hi (C.mid a hm) hsum).mp hf
    exact h ⟨a, S, hs, h0, h1, h2, ⟨hm, hd⟩, he, hz, hi0⟩

theorem Carrier.labelable_iff_special (C : Carrier tail head s t M N) :
    Labelable tail head s t M N ↔ SpecialRows tail head s t M N :=
  C.labelable_iff_cuts.trans (cut_iff_linear.trans C.linear_iff_special)

theorem Carrier.labelable_iff_no_bad (C : Carrier tail head s t M N) :
    Labelable tail head s t M N ↔ ¬ ∃ a S, BadCut tail head s t M N a S :=
  C.labelable_iff_special.trans C.special_iff_no_bad

/-- The fixed integral carrier admits a third path exactly when every
doubled-mid head reaches the third terminal inside its positive support. -/
theorem Carrier.labelable_iff_endpoints (C : Carrier tail head s t M N) :
    Labelable tail head s t M N ↔
      ∀ a, Doubled M N a → Reach tail head N (head a) (t 2) := by
  rw [C.labelable_iff_no_bad]
  constructor
  · intro h a ha
    by_contra hr
    exact h ⟨a, _, C.badCut ha hr⟩
  · rintro h ⟨a, S, hb⟩
    exact hb.fails C.nonneg (h a hb.doubled)

/-- No doubled mid arcs means no endpoint checks are needed. -/
theorem Carrier.labelable_of_empty (C : Carrier tail head s t M N)
    (hempty : ¬ ∃ a, Doubled M N a) : Labelable tail head s t M N :=
  C.labelable_iff_endpoints.mpr fun a ha => (hempty ⟨a, ha⟩).elim

/-- When a doubled-mid arc exists, the last head alone suffices. -/
theorem Carrier.labelable_iff_last (C : Carrier tail head s t M N)
    (hb : Last tail head N (Doubled M N) b) :
    Labelable tail head s t M N ↔ Reach tail head N (head b) (t 2) :=
  C.labelable_iff_endpoints.trans (hb.reach_iff _)

/-! ## Applying the criterion to literal Q2 data -/

open Foundation FixedCarrier

variable {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)
variable (C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2)

omit [Fintype V] [DecidableEq A] in
theorem of_capped (hq : I.q = 1) :
    Carrier tail head I.source I.terminal X.Mid C.carrier :=
  ⟨I.dag, I.terminal_ne_source, C.nonneg, C.mid_cap,
    fun v => (C.divergence v).trans (absorbed_eq_all hq v)⟩

omit [Fintype V] in
theorem carrierPath_iff_labelable :
    (∃ P, CarrierPathFeasible X P C.carrier) ↔
      Labelable tail head I.source I.terminal X.Mid C.carrier := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P, h.path_le, h.mid_path_cap⟩
  · rintro ⟨P, hpath, hmid⟩
    exact ⟨P, C.nonneg, C.lower, hpath, C.thin_cap, hmid, C.divergence⟩

theorem fractional_iff_endpoints (hq : I.q = 1) :
    FractionallyLabelable X C.carrier ↔
      ∀ a, Doubled X.Mid C.carrier a → Reach tail head C.carrier (head a) (I.terminal 2) :=
  (fractionallyLabelable_iff_exists_carrierPath X C).trans
    ((carrierPath_iff_labelable X C).trans (of_capped X C hq).labelable_iff_endpoints)

theorem fractional_iff_last (hq : I.q = 1)
    (hb : Last tail head C.carrier (Doubled X.Mid C.carrier) b) :
    FractionallyLabelable X C.carrier ↔ Reach tail head C.carrier (head b) (I.terminal 2) :=
  (fractional_iff_endpoints X C hq).trans (hb.reach_iff _)

/-- An integral fixed total carrier admits a jointly feasible fractional
triple with that total exactly when its red unit box is feasible. -/
theorem joint_iff_fractionallyLabelable (hq : I.q = 1) :
    (∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y ∧
      ∀ a, y 0 a + y 1 a + y 2 a = (C.carrier a : ℝ)) ↔
    FractionallyLabelable X C.carrier := by
  constructor
  · rintro ⟨y, hy, hsum⟩
    refine ⟨y 2, ?_, ?_⟩
    · intro a
      have h0 := (hy.unit 0).1 a
      have h1 := (hy.unit 1).1 a
      have h2 := (hy.unit 2).1 a
      have hle := (hy.unit_paths I.dag I.terminal_ne_source 2).2 a
      have heq := hsum a
      constructor
      · unfold labelLower
        split_ifs with hm
        · push_cast
          exact max_le (by linarith [hy.mid a hm]) h2
        · simpa using h2
      · unfold labelUpper
        push_cast
        exact le_min (by linarith) hle
    · intro v
      rw [endpointBalance_one_cast]
      exact (hy.unit 2).2 v
  · intro h
    obtain ⟨R, hR⟩ := fractionallyLabelable_to_carrierPath X C h
    obtain ⟨p, _, hload, hp⟩ := (carrierPath_iff_triple X hq _ _).mp hR
    refine ⟨_, hp.toFeasible, ?_⟩
    intro a
    rw [← hload, pathLoad]
    push_cast
    rfl

theorem joint_iff_special (hq : I.q = 1) :
    (∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y ∧
      ∀ a, y 0 a + y 1 a + y 2 a = (C.carrier a : ℝ)) ↔
    SpecialRows tail head I.source I.terminal X.Mid C.carrier :=
  (joint_iff_fractionallyLabelable X C hq).trans
    ((fractionallyLabelable_iff_exists_carrierPath X C).trans
      ((carrierPath_iff_labelable X C).trans (of_capped X C hq).labelable_iff_special))

omit [DecidableEq A] in
theorem lower_three_forces_anchor (hq : I.q = 1) (ha : X.undiscountedLower a = 3) :
    C.carrier a = 3 :=
  le_antisymm ((of_capped X C hq).load_le_three a) (ha ▸ C.lower a)

/-- If the fixed carrier obeys the lower rows, a lower-three arc is
comparable with every other positive-lower arc inside *carrier* support. -/
theorem lower_three_comparable (hq : I.q = 1) (ha : X.undiscountedLower a = 3)
    (hb : 0 < X.undiscountedLower b) (hne : a ≠ b) :
    Before tail head C.carrier a b ∨ Before tail head C.carrier b a := by
  have h1 := lower_three_forces_anchor X C hq ha
  have h2 := hb.trans_le (C.lower b)
  exact (of_capped X C hq).comparable hne (by omega)


/-! ## Original real-flow support, independent of carrier choice -/

/-- The support indicator of the original *real* flow. Its only purpose
is to specialize the relation `Reach` to the correct support graph. -/
noncomputable def aggregateSupport (a : A) : ℤ :=
  if 0 < X.aggregate a then 1 else 0

omit [Fintype V] [DecidableEq A] in
theorem aggregateSupport_pos (e : A) : 0 < aggregateSupport X e ↔ 0 < X.aggregate e := by
  unfold aggregateSupport
  split_ifs <;> simp_all

/-- Every fixed choice of decomposition weights contains a positive-weight
witness to the overlap. This need not be a uniform path across pairs. -/
theorem lower_three_positive_path
    (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) (hb : 0 < X.undiscountedLower b)
    (w : ∀ i, DirectedPath tail head I.source (I.terminal i) → ℝ)
    (hn : ∀ i p, 0 ≤ w i p) (hs : ∀ i, ∑ p, w i p = I.demand i)
    (hr : ∀ i e, X.commodity i e = ∑ p, w i p * (p.flow e : ℝ)) :
    ∃ i, ∃ p : DirectedPath tail head I.source (I.terminal i),
      0 < w i p ∧ a ∈ p.arcs ∧ b ∈ p.arcs ∧ ∀ e ∈ p.arcs, 0 < X.aggregate e := by
  apply EstablishedBounds.positive_path w hn hs hr
  have h := LowerThreeAnchor.lower_three_positive_lower_sum_gt_total X
    (X.pathDecomposition tail head) hm hq a b ha hb
  simpa [Fin.sum_univ_succ, K3Instance.d1, K3Instance.d2, K3Instance.d3,
    K3FractionalFlow.aggregate, add_assoc] using h

/-- Paths supported by an ambient load compare their own arcs inside
that support. A backward-closed cut can carry at most one unit out of
a single path, even if its terminal is also on another path. -/
theorem comparable_of_supported_path {z : V} (hdag : IsRankedDAG tail head)
    (p : DirectedPath tail head s z) (hpos : ∀ e ∈ p.arcs, 0 < N e)
    (ha : a ∈ p.arcs) (hb : b ∈ p.arcs) (hne : a ≠ b) :
    Before tail head N a b ∨ Before tail head N b a := by
  by_contra! hn
  obtain ⟨S, hc, haout, hbout⟩ := incomparable_cut hdag hn
  have hc' : Closed tail head p.flow S := by
    intro e he
    have hmem : e ∈ p.arcs :=
      (p.flow_eq_one_iff_mem e).mp (by have := p.flow_eq_zero_or_one e; omega)
    exact hc e (hpos e hmem)
  have hcut := crossing_identity tail head p.flow S
  simp only [p.div_flow, sum_endpointBalance, hc'.in_zero p.flow_nonneg, sub_zero] at hcut
  have hsub : ({a, b} : Finset A) ⊆ outCut tail head S :=
    Finset.insert_subset haout (Finset.singleton_subset_iff.mpr hbout)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p.flow) hsub
    (fun e _ _ => p.flow_nonneg e)
  rw [Finset.sum_pair hne, (p.flow_eq_one_iff_mem a).mpr ha,
    (p.flow_eq_one_iff_mem b).mpr hb] at hle
  split_ifs at hcut <;> omega

/-- Direction of precedence in the positive aggregate support is
established without reference to any integer carrier. -/
theorem lower_three_aggregate_comparable (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) (hb : 0 < X.undiscountedLower b) (hne : a ≠ b) :
    Before tail head (aggregateSupport X) a b ∨ Before tail head (aggregateSupport X) b a := by
  choose w hn hs hr using X.pathDecomposition tail head
  obtain ⟨_, p, _, hpa, hpb, hpos⟩ := lower_three_positive_path X hm hq ha hb w hn hs hr
  exact comparable_of_supported_path I.dag p
    (fun e he => (aggregateSupport_pos X e).mpr (hpos e he)) hpa hpb hne

end Msverify.K3.Q2.Endpoint
