/-
Separate path-pair multiplicities from counts of distinct residuals.
All criteria are transported to the original mathematical predicates.
-/
import Msverify.K3.Q2.Selectors.Residual

namespace Msverify.K3.Q2.Selectors.Sample

open EntryCount

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A}

structure ResidualList (A : Type*) where
  accepted : List (Raw A)
  loads : List (A → ℤ)

structure Exact (G : Sample V A) (r : ResidualList A) : Prop where
  accepted : G.pairs.filter G.shifted = r.accepted
  loads : (r.accepted.map (G.key ∘ vector)).dedup = r.loads.map G.key

/-- Each count is indexed by its actual mathematical type. -/
structure ResidualReport (G : Sample V A) (h : G.Sound)
    (t n g b m u v fg fb : ℕ) : Prop where
  total : Nat.card G.Blue = t
  pairs : Nat.card {p // ShiftedResidualFeasible h.X (G.pairLoad p)} = n
  good : Nat.card {p // ShiftedResidualFeasible h.X (G.pairLoad p) ∧
    Completes h.X (G.pairLoad p)} = g
  bad : Nat.card {p // ShiftedResidualFeasible h.X (G.pairLoad p) ∧
    ¬ Completes h.X (G.pairLoad p)} = b
  vectors : Nat.card {ν // ShiftedResidualFeasible h.X ν} = m
  finish : Nat.card {ν // ShiftedResidualFeasible h.X ν ∧ Completes h.X ν} = u
  stuck : Nat.card {ν // ShiftedResidualFeasible h.X ν ∧ ¬ Completes h.X ν} = v
  profile : ∀ ν, ShiftedResidualFeasible h.X ν →
    (Completes h.X ν → forcedCount h.X ν = fg) ∧
    (¬ Completes h.X ν → forcedCount h.X ν = fb)

structure ResidualChecked (G : Sample V A) (r : ResidualList A)
    (t n g b m u v fg fb : ℕ) : Prop where
  total : G.pairs.length = t
  pairs : r.accepted.length = n
  good : r.accepted.countP (G.canFinish ∘ vector) = g
  bad : r.accepted.countP (fun l => !G.canFinish (vector l)) = b
  vectors : r.loads.length = m
  finish : r.loads.countP G.canFinish = u
  stuck : r.loads.countP (fun ν => !G.canFinish ν) = v
  profile : ∀ ν ∈ r.loads, (G.forced ν).length = if G.canFinish ν then fg else fb

variable {r : ResidualList A}

namespace Exact

omit [Fintype V] in
theorem mem_accepted (e : G.Exact r) (h : G.Sound) (l : Raw A) :
    l ∈ r.accepted ↔ l ∈ G.pairs ∧ ShiftedResidualFeasible h.X (vector l) := by
  rw [← e.accepted, List.mem_filter]
  refine and_congr_right fun hl => ?_
  obtain ⟨p, rfl⟩ := h.decode_pair hl
  rw [vector_pack, h.shifted_eq]

omit [Fintype V] in
theorem witness (e : G.Exact r) (h : G.Sound) (l : Raw A) (hl : l ∈ r.accepted) :
    (∃ p : G.Blue, G.pack p = l ∧ G.pairLoad p = vector l) ∧
      ShiftedResidualFeasible h.X (vector l) := by
  obtain ⟨hm, hs⟩ := (e.mem_accepted h l).mp hl
  obtain ⟨p, rfl⟩ := h.decode_pair hm
  exact ⟨⟨p, rfl, (vector_pack _).symm⟩, hs⟩

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem nodup (e : G.Exact r) : r.loads.Nodup := by
  apply List.Nodup.of_map G.key
  rw [← e.loads]
  exact List.nodup_dedup _

theorem mem_loads (e : G.Exact r) (h : G.Sound) (ν : A → ℤ) :
    ν ∈ r.loads ↔ ShiftedResidualFeasible h.X ν := by
  have hm : ν ∈ r.loads ↔ G.key ν ∈ r.loads.map G.key := by
    exact ⟨fun hn => List.mem_map_of_mem hn, fun hn => by
      obtain ⟨μ, hμ, he⟩ := List.mem_map.mp hn
      exact h.key_inj he ▸ hμ⟩
  rw [hm, ← e.loads, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l, hl, he⟩
    have hν : vector l = ν := h.key_inj he
    exact hν ▸ ((e.mem_accepted h l).mp hl).2
  · intro hs
    obtain ⟨p, rfl⟩ := h.all_pairs ν hs
    refine ⟨G.pack p, (e.mem_accepted h _).mpr ?_, ?_⟩
    · exact ⟨h.mem_pairs _, by rw [vector_pack]; exact hs⟩
    · rw [Function.comp_apply, vector_pack]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
private theorem count_raw (l : List (Raw A))
    (hn : l.Nodup) (P : G.Blue → Prop)
    (he : ∀ x, x ∈ l ↔ ∃ p, G.pack p = x ∧ P p) : Nat.card {p // P p} = l.length := by
  let F : {p // P p} → {x // x ∈ l} :=
    fun p => ⟨G.pack p.val, (he _).mpr ⟨_, rfl, p.property⟩⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ h => Subtype.ext (pack_injective (congrArg Subtype.val h)), ?_⟩
    intro x
    obtain ⟨p, hp, hP⟩ := (he _).mp x.property
    exact ⟨⟨p,hP⟩, Subtype.ext hp⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb)]
  exact card_of_exact _ l hn (fun _ => Iff.rfl)

omit [Fintype V] in
private theorem count_pairs (e : G.Exact r) (h : G.Sound) (P : (A → ℤ) → Prop)
    (f : (A → ℤ) → Bool) (he : ∀ ν, ShiftedResidualFeasible h.X ν → (f ν = true ↔ P ν)) :
    Nat.card {p // ShiftedResidualFeasible h.X (G.pairLoad p) ∧ P (G.pairLoad p)} =
      r.accepted.countP (f ∘ vector) := by
  rw [List.countP_eq_length_filter]
  have hn : r.accepted.Nodup := e.accepted ▸ h.pairs_nodup.filter _
  apply count_raw (G := G) _ (hn.filter _)
  intro x
  rw [List.mem_filter, e.mem_accepted h, Function.comp_apply]
  constructor
  · rintro ⟨⟨hx, hs⟩, hf⟩
    obtain ⟨p, rfl⟩ := h.decode_pair hx
    rw [vector_pack] at hs hf
    exact ⟨p, rfl, hs, (he _ hs).mp hf⟩
  · rintro ⟨p, rfl, hs, hp⟩
    rw [vector_pack]
    exact ⟨⟨h.mem_pairs _, hs⟩, (he _ hs).mpr hp⟩

private theorem count_vectors (e : G.Exact r) (h : G.Sound) (P : (A → ℤ) → Prop)
    (f : (A → ℤ) → Bool) (he : ∀ ν, ShiftedResidualFeasible h.X ν → (f ν = true ↔ P ν)) :
    Nat.card {ν // ShiftedResidualFeasible h.X ν ∧ P ν} = r.loads.countP f := by
  rw [List.countP_eq_length_filter]
  refine card_of_exact _ _ (e.nodup.filter _) (fun ν => ?_)
  rw [List.mem_filter, e.mem_loads h]
  exact and_congr_right (he ν)

theorem report (e : G.Exact r) (h : G.Sound) {t n g b m u v fg fb : ℕ}
    (hc : G.ResidualChecked r t n g b m u v fg fb) :
    G.ResidualReport h t n g b m u v fg fb := by
  have hy := fun ν hs => h.completion_eq ν hs
  have hn (ν : A → ℤ) (hs : ShiftedResidualFeasible h.X ν) :
      (!G.canFinish ν) = true ↔ ¬ Completes h.X ν := by simp [← hy ν hs]
  refine ⟨?_, ?_, (e.count_pairs h _ _ hy).trans hc.good,
    (e.count_pairs h _ _ hn).trans hc.bad, ?_, (e.count_vectors h _ _ hy).trans hc.finish,
    (e.count_vectors h _ _ hn).trans hc.stuck, ?_⟩
  · rw [← hc.total]
    change Nat.card (_ × _) = (G.tab (G.t 0) ×ˢ G.tab (G.t 1)).length
    rw [List.length_product, Nat.card_prod, h.table.path_card, h.table.path_card]
  · rw [← hc.pairs]
    apply count_raw (G := G) _ (e.accepted ▸ h.pairs_nodup.filter _)
    intro x
    rw [e.mem_accepted h]
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨p, rfl⟩ := h.decode_pair hx
      rw [vector_pack] at hs
      exact ⟨p, rfl, hs⟩
    · rintro ⟨p, rfl, hs⟩
      rw [vector_pack]
      exact ⟨h.mem_pairs _, hs⟩
  · exact (card_of_exact _ _ e.nodup (e.mem_loads h)).trans hc.vectors
  · intro ν hs
    rw [h.forced_card, hc.profile ν ((e.mem_loads h ν).mpr hs)]
    constructor
    · exact fun hy' => if_pos ((hy ν hs).mpr hy')
    · exact fun hn' => if_neg (fun hy' => hn' ((hy ν hs).mp hy'))

end Exact

end Msverify.K3.Q2.Selectors.Sample
