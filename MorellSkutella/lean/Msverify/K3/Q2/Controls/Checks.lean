/-
Bridge between finite cut/path checks and the actual Q2 definitions.
All witnesses range over graph paths with unrestricted support.
-/
import Msverify.K3.Q2.Selectors.ResidualResults

namespace Msverify.K3.Q2.Controls

open Foundation JointFractional Crossing Selectors

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A} {tail head : A → V} {I : K3Instance tail head}

def AllCuts (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  ∀ S, FiniteCap X S → baselineDeficit X S ≤ relief X P S

def accepted (G : Sample V A) :=
  (routes G.tab G.t).filter (fun l => (G.rules.test l).good)

def redLists (G : Sample V A) := ((accepted G).map (fun l => l.2.2)).dedup

omit [Fintype V] in
theorem accepted_iff (h : G.Sound) (l : Triple A) :
    l ∈ accepted G ↔ Witness G l := by
  rw [accepted, List.mem_filter]
  constructor
  · exact fun hh => h.witness l hh.1 hh.2
  · rintro ⟨p, rfl, hp⟩
    exact ⟨h.table.mem_routes p, (Rules.good_iff (r := G.rules) h.covers p).mpr hp⟩

omit [Fintype V] in
theorem routing_count (h : G.Sound) :
    Nat.card {p // PathFeasible G.tail G.head G.s G.t G.rules.T G.rules.M G.rules.lower p} =
      (accepted G).length := by
  rw [h.table.count G.rules _ Result.good (Rules.good_iff (r := G.rules) h.covers),
      List.countP_map, List.countP_eq_length_filter]
  rfl

theorem red_iff (h : G.Sound) (P : DirectedPath G.tail G.head G.s (G.t 2)) :
    P.arcs ∈ redLists G ↔ AllCuts h.X P := by
  rw [AllCuts, ← residual_exists_iff_all_finite_relief h.X (h.X.pathDecomposition _ _),
    ← carrierPath_exists_iff_residual_exists, redLists, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨p,rfl,hp⟩ := (accepted_iff h l).mp hl
    exact ⟨pathLoad p, (h.carrier_iff _ _).mpr ⟨p, DirectedPath.ext he, rfl, hp⟩⟩
  · rintro ⟨N, hn⟩
    obtain ⟨p, rfl, _, hp⟩ := (h.carrier_iff _ _).mp hn
    exact ⟨encode p, (accepted_iff h _).mpr ⟨p,rfl,hp⟩, rfl⟩

theorem red_count (h : G.Sound) :
    Nat.card {P // AllCuts h.X P} = (redLists G).length := by
  let F : {P // AllCuts h.X P} → {l // l ∈ redLists G} :=
    fun P => ⟨P.val.arcs, (red_iff h P.val).mpr P.property⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ e => Subtype.ext (DirectedPath.ext (congrArg Subtype.val e)), ?_⟩
    rintro ⟨l, hl⟩
    have hmem := hl
    rw [redLists, List.mem_dedup, List.mem_map] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    obtain ⟨p,rfl,_⟩ := (accepted_iff h t).mp ht
    exact ⟨⟨p 2, (red_iff h (p 2)).mp hl⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb)]
  exact card_of_exact _ _ (List.nodup_dedup _) (fun _ => Iff.rfl)

def thin (G : Sample V A) (S : Finset V) :=
  (outCut G.tail G.head S).filter fun a => a ∈ G.rules.thin

def mid (G : Sample V A) (S : Finset V) :=
  (outCut G.tail G.head S).filter fun a => a ∈ G.rules.mid

def deficit (G : Sample V A) (S : Finset V) : ℤ :=
  (∑ v ∈ S, (endpointBalance G.s (G.t 0) 1 v + endpointBalance G.s (G.t 1) 1 v)) +
    (∑ a ∈ inCut G.tail G.head S, G.rules.lower a) - (thin G S).card - (mid G S).card

def score (G : Sample V A) (S : Finset V) (p : List A) : ℤ :=
  (∑ a ∈ inCut G.tail G.head S, if 1 ≤ G.rules.lower a then bit p a else 0) -
    ∑ a ∈ outCut G.tail G.head S, if a ∈ G.rules.thin then bit p a else 0

omit [Fintype V] [DecidableEq A] in
theorem finite_iff (h : G.Sound) (S : Finset V) :
    FiniteCap h.X S ↔ ∀ a ∈ outCut G.tail G.head S, a ∈ G.rules.thin ∨ a ∈ G.rules.mid := by
  rw [FiniteCap, h.thin_eq, h.mid_eq]
  rfl

omit [Fintype V] in
theorem thin_eq (h : G.Sound) (S : Finset V) : thinExits h.X S = thin G S := by
  ext a
  simp [thinExits, thin, h.thin_eq, Rules.T]

omit [Fintype V] in
theorem mid_eq (h : G.Sound) (S : Finset V) : midExits h.X S = mid G S := by
  ext a
  simp [midExits, mid, h.mid_eq, Rules.M]

omit [Fintype V] in
theorem deficit_eq (h : G.Sound) (S : Finset V) : baselineDeficit h.X S = deficit G S := by
  rw [baselineDeficit, thin_eq h, mid_eq h, h.lower_eq]
  simp_rw [lower_eq_pair h.q_one]
  rfl

omit [Fintype V] in
theorem score_eq (h : G.Sound) (S : Finset V) (P : DirectedPath G.tail G.head G.s (G.t 2)) :
    relief h.X P S = score G S P.arcs := by
  rw [relief, usableEntryCount, thinPathExitCount, h.lower_eq]
  unfold score
  simp_rw [bit_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ G.rules.thin
  · simp [thinPathExitIndicator, h.thin_eq, Rules.T, ha]
    rfl
  · simp [thinPathExitIndicator, h.thin_eq, Rules.T, ha]

end Msverify.K3.Q2.Controls
