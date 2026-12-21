/-
The parallel chains of Liu and Reis, arXiv:2511.18546v1, §2, Figure 1, p. 3.
The shape specifies every arc by endpoints, and gives all attachments.
-/
import Msverify.Question

namespace Msverify.ExternalInputs.Chairman

open Finset

variable {V A : Type*} {m n : ℕ} {tail head : A → V} {s : V} {t : Fin n → V}

/-- Column j has an exit from every chain. Along each chain the column
numbers decrease, so the arc entering site (i,j) carries a prefix. -/
structure Chains (tail head : A → V) (s : V) (t : Fin n → V) (m : ℕ) where
  site : Fin m → Fin n → V
  rail : Fin m → Fin n → A
  exitArc : Fin m → Fin n → A
  distinct : ∀ i j a b, site i j = site a b → i = a ∧ j = b
  offSource : ∀ i j, site i j ≠ s
  offTerminals : ∀ i j b, site i j ≠ t b
  railTail : ∀ i j, tail (rail i j) =
    if h : j.val + 1 < n then site i ⟨j.val + 1, h⟩ else s
  railHead : ∀ i j, head (rail i j) = site i j
  exitTail : ∀ i j, tail (exitArc i j) = site i j
  exitHead : ∀ i j, head (exitArc i j) = t j
  covers : ∀ a, ∃ i j, a = rail i j ∨ a = exitArc i j

namespace Chains

variable (G : Chains tail head s t m)

lemma exit_eq {i a : Fin m} {j b : Fin n} :
    G.exitArc i j = G.exitArc a b ↔ i = a ∧ j = b := by
  constructor
  · intro eq
    apply G.distinct
    rw [← G.exitTail, ← G.exitTail, eq]
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma extend {u v : V} (p : DirectedPath tail head s u)
    (a : A) (hta : tail a = u) (hha : head a = v)
    (hs : v ≠ s) (hfresh : ∀ b ∈ p.arcs, head b ≠ v) :
    ∃ q : DirectedPath tail head s v, q.arcs = p.arcs ++ [a] := by
  have ha : a ∉ p.arcs := fun h => hfresh a h hha
  have hv : v ∉ p.arcs.map head := by
    intro h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
    exact hfresh b hb eq
  refine ⟨⟨p.arcs ++ [a], by simp, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨ha, p.arc_nodup⟩
  · rw [List.head_append_of_ne_nil p.arcs_ne_nil, p.start_eq]
  · rw [List.getLast_append_singleton, hha]
  · apply p.chain.append (by simp)
    simp [List.getLast?_eq_some_getLast p.arcs_ne_nil, p.end_eq, hta]
  · rw [List.map_append, List.map_singleton, hha, ← List.cons_append, List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨by simp [hs, hv], p.vertex_nodup⟩

/-- Walk down from the source to the requested site. The head of each
arc is a site of this chain at or above the requested column. -/
private lemma to_site (i : Fin m) (j : Fin n) :
    ∃ p : DirectedPath tail head s (G.site i j),
      ∀ a ∈ p.arcs, ∃ k, j ≤ k ∧ head a = G.site i k := by
  by_cases hj : j.val + 1 < n
  · let b : Fin n := ⟨j.val + 1, hj⟩
    have hjb : j < b := by exact Nat.lt_succ_self _
    obtain ⟨p, hp⟩ := to_site i b
    have fresh (a) (ha : a ∈ p.arcs) : head a ≠ G.site i j := by
      obtain ⟨k, hk, he⟩ := hp a ha
      intro eq
      have hkj := (G.distinct i k i j (he.symm.trans eq)).2
      exact hjb.not_ge (hkj ▸ hk)
    obtain ⟨q, hq⟩ := extend p (G.rail i j) (by rw [G.railTail, dif_pos hj])
      (G.railHead i j) (G.offSource i j) fresh
    refine ⟨q, fun a ha => ?_⟩
    rw [hq, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨k, hk, he⟩ := hp a ha
      exact ⟨k, hjb.le.trans hk, he⟩
    · exact ⟨j, le_rfl, G.railHead i j⟩
  · let p : DirectedPath tail head s (G.site i j) :=
      ⟨[G.rail i j], by simp, by simp, by simp [G.railTail, hj],
        by simp [G.railHead], by simp, by simp [G.railHead, (G.offSource i j).symm]⟩
    refine ⟨p, fun a ha => ?_⟩
    have eq : a = G.rail i j := List.mem_singleton.mp ha
    exact ⟨j, le_rfl, eq.symm ▸ G.railHead i j⟩
termination_by n - j.val
decreasing_by omega

lemma path (ht : ∀ j, t j ≠ s) (i : Fin m) (j : Fin n) :
    ∃ p : DirectedPath tail head s (t j),
      ∀ a b, G.exitArc a b ∈ p.arcs ↔ a = i ∧ b = j := by
  obtain ⟨p, hp⟩ := G.to_site i j
  have fresh (c) (hc : c ∈ p.arcs) (b) : head c ≠ t b := by
    obtain ⟨k, _, eq⟩ := hp c hc
    rw [eq]
    exact G.offTerminals i k b
  obtain ⟨q, hq⟩ := extend p _ (G.exitTail i j) (G.exitHead i j) (ht j) (fun c hc => fresh c hc j)
  refine ⟨q, fun a b => ?_⟩
  have hn : G.exitArc a b ∉ p.arcs := fun h => fresh _ h b (G.exitHead a b)
  rw [hq, List.mem_append, List.mem_singleton, G.exit_eq, or_iff_right hn]

include G in
lemma ranked (ht : ∀ j, t j ≠ s) : IsRankedDAG tail head := by
  classical
  let rank := fun v => if h : ∃ j i, G.site i j = v then n - h.choose.val
    else if v = s then 0 else n + 1
  have atSite (i j) : rank (G.site i j) = n - j.val := by
    have h : ∃ b a, G.site a b = G.site i j := ⟨j, i, rfl⟩
    obtain ⟨a, ha⟩ := h.choose_spec
    simp only [rank, dif_pos h, (G.distinct a _ i j ha).2]
  have atSource : rank s = 0 := by
    simp [rank, G.offSource]
  have atEnd (j) : rank (t j) = n+1 := by
    simp [rank, G.offTerminals, ht j]
  refine ⟨rank, fun a => ?_⟩
  obtain ⟨i, j, rfl | rfl⟩ := G.covers a
  · rw [G.railTail, G.railHead, atSite]
    split
    · rw [atSite]
      change n - (j.val + 1) < n - j.val
      omega
    · rw [atSource]
      omega
  · rw [G.exitTail, G.exitHead, atSite, atEnd]
    omega

variable [Fintype A] [DecidableEq A] [DecidableEq V] {d : Fin n → ℝ} {x : A → ℝ}

omit [Fintype A] [DecidableEq V] in
lemma route (ht : ∀ j, t j ≠ s) (d : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∃ p : Routing tail head s t, ∀ i j,
      routingLoad tail head d p (G.exitArc i j) = if i = σ j then d j else 0 := by
  choose p hp using fun j => G.path ht (σ j) j
  refine ⟨p, fun i j => ?_⟩
  unfold routingLoad
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · by_cases hij : i = σ j
    · have hmem := (hp j i j).mpr ⟨hij, rfl⟩
      rw [((p j).flow_eq_one_iff_mem _).mpr hmem, if_pos hij]
      simp
    · have hn : G.exitArc i j ∉ (p j).arcs := fun h => hij ((hp j i j).mp h).1
      rw [((p j).flow_eq_zero_iff_not_mem _).mpr hn, if_neg hij]
      simp
  · intro k _ hkj
    have hn : G.exitArc i j ∉ (p k).arcs := fun h => hkj ((hp k i j).mp h).2.symm
    rw [((p k).flow_eq_zero_iff_not_mem _).mpr hn]
    simp

omit [DecidableEq A] in
/-- The exit arcs for column j are exactly the arcs entering terminal j. -/
lemma column (hi : Function.Injective t) (ht : ∀ j, t j ≠ s)
    (hx : C1.EquationOne tail head s t d x) (j : Fin n) :
    ∑ i, x (G.exitArc i j) = d j := by
  classical
  have no : univ.filter (fun a => tail a = t j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    have eq := (mem_filter.mp ha).2
    obtain ⟨i, b, rfl | rfl⟩ := G.covers a
    · rw [G.railTail] at eq
      split at eq
      · exact G.offTerminals _ _ _ eq
      · exact ht j eq.symm
    · rw [G.exitTail] at eq
      exact G.offTerminals _ _ _ eq
  have enters : univ.filter (fun a => head a = t j) =
      univ.image (fun i => G.exitArc i j) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro eq
      obtain ⟨i, b, rfl | rfl⟩ := G.covers a
      · rw [G.railHead] at eq
        exact (G.offTerminals _ _ _ eq).elim
      · rw [G.exitHead] at eq
        exact ⟨i, by rw [hi eq]⟩
    · rintro ⟨i, rfl⟩
      exact G.exitHead i j
  have bal := hx.2.1 j
  rw [div, no, sum_empty, zero_sub, neg_neg, enters, sum_image] at bal
  · exact bal
  · exact fun _ _ _ _ eq => (G.exit_eq.mp eq).1

private def sectionSites (i : Fin m) (j : Fin n) : Finset V :=
  (Iic j).image (G.site i)

omit [Fintype A] [DecidableEq A] in
private lemma mem_sites (i a : Fin m) (j b : Fin n) :
    G.site a b ∈ G.sectionSites i j ↔ a = i ∧ b ≤ j := by
  simp only [sectionSites, mem_image, mem_Iic]
  constructor
  · rintro ⟨k, hk, eq⟩
    obtain ⟨rfl, rfl⟩ := G.distinct i k a b eq
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨b, hb, rfl⟩

omit [Fintype A] [DecidableEq A] in
private lemma rail_tail_in (i a : Fin m) (j b : Fin n) :
    tail (G.rail a b) ∈ G.sectionSites i j ↔ a = i ∧ b < j := by
  rw [G.railTail]
  split
  · rw [G.mem_sites]
    exact and_congr_right fun _ => Iff.rfl
  · have hs : s ∉ G.sectionSites i j := by simp [sectionSites, G.offSource]
    simp [hs, show ¬ b < j by omega]

private lemma out_sites (i : Fin m) (j : Fin n) :
    outCut tail head (G.sectionSites i j) = (Iic j).image (G.exitArc i) := by
  ext a
  simp only [outCut, mem_filter, mem_univ, true_and, mem_image, mem_Iic]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨r, b, rfl | rfl⟩ := G.covers a
    · rw [G.railHead, G.mem_sites] at h2
      obtain ⟨heq, hl⟩ := (G.rail_tail_in i r j b).mp h1
      exact (h2 ⟨heq, hl.le⟩).elim
    · rw [G.exitTail, G.mem_sites] at h1
      exact ⟨b, h1.2, by rw [h1.1]⟩
  · rintro ⟨b, hb, rfl⟩
    rw [G.exitTail, G.mem_sites, G.exitHead]
    exact ⟨⟨rfl, hb⟩, by simp [sectionSites, G.offTerminals]⟩

omit [DecidableEq A] in
private lemma in_sites (i : Fin m) (j : Fin n) :
    inCut tail head (G.sectionSites i j) = {G.rail i j} := by
  ext a
  simp only [inCut, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨r, b, rfl | rfl⟩ := G.covers a
    · rw [G.railHead, G.mem_sites] at h2
      obtain ⟨rfl, hl⟩ := h2
      rw [G.rail_tail_in] at h1
      have eq : b = j := hl.eq_or_lt.resolve_right (fun h => h1 ⟨rfl, h⟩)
      rw [eq]
    · rw [G.exitHead] at h2
      simp [sectionSites, G.offTerminals] at h2
  · rintro rfl
    rw [G.rail_tail_in, G.railHead, G.mem_sites]
    simp

/-- Summing balance on the sites of one row in the prefix. The same
identity applies to the supplied flow and the actual routing load. -/
lemma rail_load (hx : C1.EquationOne tail head s t d x) (i : Fin m) (j : Fin n) :
    x (G.rail i j) = ∑ b ∈ Iic j, x (G.exitArc i b) := by
  have zero : ∑ v ∈ G.sectionSites i j, div tail head x v = 0 := by
    apply sum_eq_zero
    intro v hv
    obtain ⟨b, _, rfl⟩ := mem_image.mp hv
    exact neg_eq_zero.mp (hx.2.2.2 _ (G.offSource i b) (G.offTerminals i b))
  rw [crossing_identity, G.out_sites, G.in_sites, sum_singleton, sum_image] at zero
  · exact (sub_eq_zero.mp zero).symm
  · exact fun _ _ _ _ eq => (G.exit_eq.mp eq).2

end Chains

end Msverify.ExternalInputs.Chairman
