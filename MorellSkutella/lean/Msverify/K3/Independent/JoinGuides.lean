/- Combine omissions on opposite sides of a shared frontier. -/
import Msverify.K3.Independent.ThreeMissed

namespace Msverify.K3.JoinGuides

open Finset Frontier Omit Depth Detour

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H : A} {P Q : DirectedPath tail head I.source (I.terminal 2)}

theorem join (h : Split X C H) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hh : P.flow H = 1) (hq : Covers X.aggregate (I.d2+I.d3) Q) :
    ∃ R : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) R ∧
      (∀ v ∈ C, v ∈ I.source :: R.arcs.map head → v ∈ I.source :: P.arcs.map head) ∧
      ∀ v ∉ C, v ∈ I.source :: R.arcs.map head → v ∈ I.source :: Q.arcs.map head := by
  obtain ⟨ρ,hr,ho,_⟩ := ranked I.dag h.init (head H)
  have hQ := hq.2 P hp.1 H hh h.high.le
  obtain ⟨R,hr'⟩ := change hr Q P hQ hh (I.terminal_ne_source 2)
  refine ⟨R,⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    rw [hr'] at ha
    split at ha
    · exact hp.1 a ha
    exact hq.1 a ha
  · intro p sp a ha hx
    rw [hr']
    split
    · exact hp.2 p sp a ha hx
    exact hq.2 p sp a ha hx
  · intro v hv hm
    rcases List.mem_cons.mp hm with he|he
    · exact List.mem_cons.mpr (.inl he)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have he := (R.flow_eq_one_iff_mem a).mpr ha
    rw [hr',if_pos ((hr a).trans (ho _ hv _ h.right))] at he
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
      ((P.flow_eq_one_iff_mem a).mp he))
  intro v hv hm
  rcases List.mem_cons.mp hm with he|he
  · exact List.mem_cons.mpr (.inl he)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have he := (R.flow_eq_one_iff_mem a).mpr ha
  rw [hr'] at he
  have hu : Q.flow a = 1 := by
    split at he
    · rename_i he'
      by_cases eq : a = H
      · exact eq.symm ▸ hQ
      rcases arranged hr P he hh eq with hn|hn
      · exact ((ho _ h.left _ hv).not_ge hn).elim
      exact (he'.not_ge hn).elim
    exact he
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
    ((Q.flow_eq_one_iff_mem a).mp hu))


def AvoidsBoth (X : K3FractionalFlow tail head I) : Prop :=
  ∃ Q : DirectedPath tail head I.source (I.terminal 2),
    Covers X.aggregate (I.d2+I.d3) Q ∧
    I.terminal 0 ∉ I.source :: Q.arcs.map head ∧ I.terminal 1 ∉ I.source :: Q.arcs.map head

theorem four (he : I.d1 = I.d2) (bad : Fails X) (ht : Function.Injective I.terminal)
    (ha : AvoidsBoth X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P ∧ P.arcs.length + 5 ≤ Fintype.card V := by
  obtain ⟨C,H,g,h,P,hp,hh,hg,w,hw,hne,hm⟩ := ThreeMissed.two_early he bad
  obtain ⟨Q,hq,h₀,h₁⟩ := ha
  obtain ⟨R,hr,hp',hq'⟩ := join h.toSplit hp hh hq
  let T := (I.source :: R.arcs.map head).toFinset
  have hv : tail g ∈ C := (mem_filter.mp h.crossing).2.1
  have hn : tail g ∉ T := fun h' => hg (hp' _ hv (List.mem_toFinset.mp h'))
  have hn' : w ∉ insert (tail g) T := fun h' =>
    hm (hp' _ hw (List.mem_toFinset.mp ((mem_insert.mp h').resolve_left hne)))
  have ht' (i : Fin 3) (hi : I.terminal i ∉ I.source :: Q.arcs.map head) :
      I.terminal i ∉ insert w (insert (tail g) T) := by
    intro h'
    rcases mem_insert.mp h' with eq|h'
    · exact h.dest i (eq.symm ▸ hw)
    rcases mem_insert.mp h' with eq|h'
    · exact h.dest i (eq.symm ▸ hv)
    exact hi (hq' _ (h.dest i) (List.mem_toFinset.mp h'))
  have hz : I.terminal 1 ∉ insert (I.terminal 0) (insert w (insert (tail g) T)) :=
    fun h' => ht' 1 h₁ ((mem_insert.mp h').resolve_left (ht.ne (by decide)))
  have hl := Finset.card_le_univ
    (insert (I.terminal 1) (insert (I.terminal 0) (insert w (insert (tail g) T))))
  rw [card_insert_of_notMem hz,card_insert_of_notMem (ht' 0 h₀),
    card_insert_of_notMem hn',card_insert_of_notMem hn] at hl
  unfold T at hl
  rw [List.toFinset_card_of_nodup (show (I.source :: R.arcs.map head).Nodup from R.vertex_nodup),
    List.length_cons,List.length_map] at hl
  exact ⟨R,hr,hl⟩

end Msverify.K3.JoinGuides
