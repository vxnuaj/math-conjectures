/- A split at the tail of the last high arc. -/
import Msverify.K3.Independent.PoolGraph
import Msverify.K3.Independent.LatePool
import Msverify.K3.Independent.TwelveVertices

namespace Msverify.K3.Pooled

open Finset Frontier Omit Depth Independent.Suffix.Slots

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {C S : Finset V} {H g : A}
  {P : DirectedPath tail head I.source (I.terminal 2)}

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem chain {l : List A} (hn : l ≠ []) (hc : l.IsChain (fun a b => head a = tail b)) :
    l.map tail ++ [head (l.getLast hn)] = tail (l.head hn) :: l.map head := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h := ih (by simp) hc.tail
      rw [List.head_cons,← hc.rel] at h
      exact congrArg (List.cons (tail a)) h

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem vertices {s t : V} (p : DirectedPath tail head s t) :
    p.arcs.map tail ++ [t] = s :: p.arcs.map head := by
  simpa only [p.start_eq,p.end_eq] using chain p.arcs_ne_nil p.chain

theorem early_bound (h : Pool X C H S) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hh : P.flow H = 1) (last : ∀ a, tail a = tail H → head a ∉ C) :
    ∃ m : ℕ, I.d2 < m * (I.d2-I.d3) ∧ 2*m+1 ≤ C.card := by
  have hs : head H ≠ I.source := fun he => h.right (he.symm ▸ h.src)
  obtain ⟨q,hq⟩ := (data h).guide (ranked h) (I.terminal_ne_source 2)
  obtain ⟨m,hm,hl,_⟩ := (data h).length (ranked h) hs (I.terminal_ne_source 2) hq (blocked h)
  obtain ⟨g,hg,hx,he,hgq,r,_,eq⟩ := restore h (h.dest 2) q hq.1
  have hn : head g ∉ S := by
    intro hin
    simp [sink,hin] at he
    exact h.outside (he ▸ hin)
  have ho := h.obstruction g hg hx hn
  have hne : tail g ≠ tail H := by
    obtain ⟨p,_,hk,hv⟩ := Detour.Ahead.bypass ho (Detour.ahead_of_cover ho hp hh)
    have h1 := hk H hh h.high.le
    intro h'
    apply hv
    rw [h',← vertices]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := tail) ((p.flow_eq_one_iff_mem H).mp h1))
  have ht (a) (ha : a ∈ q.arcs) : tail a ∈ C := by
    by_contra hn
    simpa [early,hn] using hq.1 a ((q.flow_eq_one_iff_mem a).mpr ha)
  have hg1 : r.flow g = 1 := by rw [eq,hgq]
  have sub : (q.arcs.map tail).toFinset ⊆ C.erase (tail H) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    refine mem_erase.mpr ⟨fun he => ?_,ht a ha⟩
    have hc : a ∈ outCut tail head C := mem_filter.mpr ⟨mem_univ _,ht a ha,last a he⟩
    have h1 : r.flow a = 1 := by rw [eq]; exact (q.flow_eq_one_iff_mem _).mpr ha
    have hne' : a ≠ g := fun h' => hne (h' ▸ he)
    have hle := sum_le_sum_of_subset_of_nonneg (f := r.flow)
      (show ({a,g} : Finset A) ⊆ outCut tail head C from
        insert_subset hc (singleton_subset_iff.mpr hg))
      (fun e _ _ => r.flow_nonneg e)
    rw [sum_pair hne',h1,hg1,path_sum h.init h.src (mem_filter.mp hg).2.2 r] at hle
    omega
  have nd : (q.arcs.map tail).Nodup :=
    List.Nodup.of_append_left (by rw [vertices]; exact q.vertex_nodup :
      (q.arcs.map tail ++ [I.terminal 2]).Nodup)
  have hle := card_le_card sub
  rw [List.toFinset_card_of_nodup nd,List.length_map,card_erase_of_mem h.left] at hle
  have := card_pos.mpr (show C.Nonempty from ⟨_,h.left⟩)
  exact ⟨m,hm,by omega⟩


theorem short_pool (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ C H S, P.flow H = 1 ∧ Pool X C H S ∧ (∀ a, tail a = tail H → head a ∉ C) := by
  obtain ⟨C,H,S,hh,h⟩ := exists_pool he hp bad
  obtain ⟨ρ,hr,ho,_⟩ := Detour.ranked I.dag h.init (tail H)
  let T := C.filter fun v => ρ v ≤ ρ (tail H)
  have init (a) (ha : head a ∈ T) : tail a ∈ T := by
    obtain ⟨hc,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.init a hc,(hr a).le.trans hl⟩
  have ht : Split X T H := by
    refine ⟨he,init,mem_filter.mpr ⟨h.src,Detour.start hr P hh⟩,
      fun i hm => h.dest i (mem_filter.mp hm).1,mem_filter.mpr ⟨h.left,le_rfl⟩,
      fun hm => h.right (mem_filter.mp hm).1,h.high⟩
  have hc : Clear X T := by
    intro p hs a ha hf
    by_cases hm : tail a ∈ C
    · by_contra! hx
      apply ha
      refine mem_filter.mpr ⟨hm,?_⟩
      by_cases hn : a = H
      · rw [hn]
      rcases Detour.arranged hr P (hp.2 p hs a hf hx.le) hh hn with hl|hl
      · exact (hr a).le.trans hl
      exact ((ho _ hm _ h.right).not_ge hl).elim
    exact h.clear p hs a hm hf
  obtain ⟨U,hU⟩ := of_clear ht hc bad hp.1 hh
  exact ⟨T,H,U,hh,hU,fun a ha hm =>
    (hr a).not_ge (by rw [ha]; exact (mem_filter.mp hm).2)⟩

theorem necessary (X : K3FractionalFlow tail head I) (ht : Function.Injective I.terminal)
    (h : Fails X) : 14 ≤ Fintype.card V := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp⟩ := thread (EqualTop.reduced X) rfl
  obtain ⟨C,H,S,hh,hc,hl⟩ := short_pool rfl hp bad
  obtain ⟨m,hm,hM⟩ := early_bound hc hp hh hl
  obtain ⟨n,hn,hN⟩ := hc.late_bound bad ht hp.1 hh
  have := lengths I.d3_pos I.d3_le_d2 hm hn
  have := card_add_card_compl C
  omega

open C1

theorem thirteen_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 13) : Good tail head s t d x := by
  by_contra bad
  have hf := (equationOne_iff ht hne).mp hx
  obtain ⟨σ,hs⟩ := exists_sort d
  let K : K3Instance tail head :=
    ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic tail head).mpr hac,fun i => hne (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp flow
  have h : Fails Y := by
    rintro ⟨r,hr⟩
    obtain ⟨p,hp⟩ := unpermute (d := d) σ r
    refine bad ⟨p,fun a => ?_⟩
    rw [hp,sorted_maximum hs,← hY]
    have hb : |routingLoad tail head (d ∘ σ) r a - Y.aggregate a| ≤ (d ∘ σ) 0 := hr a
    have := abs_le.mp hb
    constructor <;> linarith
  have := necessary Y (ht.comp σ.injective) h
  omega

end Msverify.K3.Pooled
