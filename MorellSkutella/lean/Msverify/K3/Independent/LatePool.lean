/- Count the late vertices forced by a pool with a supported light continuation. -/
import Msverify.K3.Independent.SuffixSlotPool
import Msverify.K3.Independent.SuffixCone
import Msverify.K3.Independent.SuffixLate
import Msverify.K3.Independent.Detour

namespace Msverify.K3.Independent.Suffix.Slots

open Finset Frontier Omit Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {C S : Finset V} {H : A}
  {P : DirectedPath tail head I.source (I.terminal 2)}

/-- The late spare arcs, a middle exit, the high crossing and the two
omitted heavy terminals all contribute different vertices outside C. -/
theorem Pool.late_bound (h : Pool X C H S) (bad : Fails X) (ht : Function.Injective I.terminal)
    (hp : Supported X.aggregate P) (hh : P.flow H = 1) :
    ∃ n : ℕ, I.d2 < n * I.d3 ∧ 2*n+3 ≤ (Cᶜ).card := by
  obtain ⟨Q,hq,h₀,h₁⟩ := Region.both_missed h.tied bad
  have hQ := hq.2 P hp H hh h.high.le
  obtain ⟨n,hn,hs⟩ := Late.spare_bound h.toSplit hQ hq.1 bad
  obtain ⟨e,_,he,heq,hl,hu,_⟩ := h.exit hq.1 hQ
  let T := Late.lateSpare X Q C
  have he' : e ∉ T := fun ha => (mem_filter.mp (mem_filter.mp ha).1).2.1 ⟨hl,hu⟩
  have hH : H ∉ insert e T := by
    intro ha
    rcases mem_insert.mp ha with rfl|ha
    · exact he h.left
    exact (mem_filter.mp ha).2 h.left
  let J := insert H (insert e T)
  have onPath (a) (ha : a ∈ J) : Q.flow a = 1 ∧ head a ∉ C := by
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨hQ,h.right⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨heq,fun hm => he (h.init a hm)⟩
    exact ⟨(Q.flow_eq_one_iff_mem _).mpr
        (List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp ha).1).1),
      fun hm => (mem_filter.mp ha).2 (h.init a hm)⟩
  have inj : Set.InjOn head ↑J := by
    obtain ⟨ρ,hr⟩ := I.dag
    intro a ha b hb hab
    by_contra hn
    rcases Detour.arranged hr Q (onPath a ha).1 (onPath b hb).1 hn with he|he
    · rw [hab] at he
      exact (hr b).not_ge he
    rw [← hab] at he
    exact (hr a).not_ge he
  have absent (i : Fin 3) (hi : I.terminal i ∉ I.source :: Q.arcs.map head) :
      I.terminal i ∉ J.image head := by
    intro hm
    obtain ⟨a,ha,hv⟩ := mem_image.mp hm
    exact hi (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨a,(Q.flow_eq_one_iff_mem a).mp (onPath a ha).1,hv⟩))
  have hne : I.terminal 1 ∉ insert (I.terminal 0) (J.image head) := fun hm =>
    absent 1 h₁ ((mem_insert.mp hm).resolve_left (ht.ne (by decide)))
  have sub : insert (I.terminal 1) (insert (I.terminal 0) (J.image head)) ⊆ Cᶜ := by
    refine insert_subset (mem_compl.mpr (h.dest 1))
      (insert_subset (mem_compl.mpr (h.dest 0)) ?_)
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_compl.mpr (onPath a ha).2
  have le := card_le_card sub
  rw [card_insert_of_notMem hne,card_insert_of_notMem (absent 0 h₀),
    card_image_iff.mpr inj] at le
  dsimp only [J] at le
  rw [card_insert_of_notMem hH,card_insert_of_notMem he'] at le
  refine ⟨n,hn,?_⟩
  unfold T at le
  omega

end Msverify.K3.Independent.Suffix.Slots
