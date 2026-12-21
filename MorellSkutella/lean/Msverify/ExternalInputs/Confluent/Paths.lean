/- Positive paths and exact decomposition for a single destination. -/
import Msverify.ExternalInputs.DGG.State

namespace Msverify.Confluent

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {t : V} {f : A → ℝ}

omit [Fintype V] [DecidableEq A] in
private theorem positive_out (hn : ∀ e, 0 ≤ f e) {w : V}
    (ho : 0 < ∑ e with u e = w, f e) : ∃ e, u e = w ∧ 0 < f e := by
  obtain ⟨e, he, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun e _ => hn e)).mp ho
  exact ⟨e, (Finset.mem_filter.mp he).2, hp⟩

/- A positive exit yields a positive path to the only possible deficit vertex. -/
omit [DecidableEq A] in
private theorem trace {ρ : V → ℕ} (hr : ∀ e, ρ (u e) < ρ (v e))
    (hn : ∀ e, 0 ≤ f e) (hd : ∀ w, w ≠ t → 0 ≤ div u v f w)
    (w : V) (ho : ∃ e, u e = w ∧ 0 < f e) :
    ρ w < ρ t ∧ ∃ p : DirectedPath u v w t,
      ∀ a ∈ p.arcs, 0 < f a ∧ ρ w < ρ (v a) := by
  classical
  let good (x : V) := ρ x < ρ t ∧ ∃ p : DirectedPath u v x t,
    ∀ a ∈ p.arcs, 0 < f a ∧ ρ x < ρ (v a)
  let bad := Finset.univ.filter fun x => (∃ e, u e = x ∧ 0 < f e) ∧ ¬good x
  by_contra h
  have hbad : bad.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, h⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image bad ρ hbad
  obtain ⟨_, ⟨e, rfl, he⟩, hfail⟩ := Finset.mem_filter.mp hx
  apply hfail
  by_cases ht : v e = t
  · refine ⟨ht ▸ hr e, ⟨[e], by simp, by simp, rfl, ht, by simp, ?_⟩, ?_⟩
    · simp [show u e ≠ v e from fun h => (hr e).ne (congrArg ρ h)]
    · simpa using And.intro he (hr e)
  have hin : 0 < ∑ a with v a = v e, f a :=
    (Finset.sum_pos_iff_of_nonneg (fun a _ => hn a)).mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he⟩
  have next := positive_out (u := u) hn (hin.trans_le (sub_nonneg.mp (hd _ ht)))
  have hg : good (v e) := by
    by_contra h'
    exact (hr e).not_ge (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, next, h'⟩))
  obtain ⟨hlt, p, hp⟩ := hg
  have htail : ∀ a ∈ p.arcs, ρ (u e) < ρ (v a) :=
    fun a ha => (hr e).trans (hp a ha).2
  have hverts : (u e :: (e :: p.arcs).map v).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, p.vertex_nodup⟩
    intro hm
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    have lt : ρ (u e) < ρ (v a) := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hr _
      · exact htail _ ha
    exact lt.ne (congrArg ρ heq.symm)
  refine ⟨(hr e).trans hlt,
    ⟨e :: p.arcs, by simp, List.Nodup.of_map v hverts.tail, rfl, ?_, ?_, hverts⟩, ?_⟩
  · rw [List.getLast_cons p.arcs_ne_nil]
    exact p.end_eq
  · apply p.chain.cons
    intro a ha
    rw [List.head?_eq_some_head p.arcs_ne_nil] at ha
    simp at ha
    subst a
    exact p.start_eq.symm
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨he, hr _⟩
    · exact ⟨(hp _ ha).1, htail _ ha⟩

omit [DecidableEq A] in
theorem out_zero (hr : IsRankedDAG u v) (hn : ∀ e, 0 ≤ f e)
    (hd : ∀ w, w ≠ t → 0 ≤ div u v f w) : ∀ e, u e = t → f e = 0 := by
  obtain ⟨ρ, hρ⟩ := hr
  intro e he
  apply le_antisymm _ (hn e)
  exact not_lt.mp fun hp => (lt_irrefl (ρ t)) (trace hρ hn hd t ⟨e, he, hp⟩).1

/- On a confluent support, the divergences away from the sink determine every arc. -/
omit [Fintype V] [DecidableEq A] in
private theorem determine {g : A → ℝ} (hr : IsRankedDAG u v) (hn : ∀ e, 0 ≤ f e)
    (hu : ∀ w, DGG.OneOut u f w) (hz : ∀ e, u e = t → f e = 0)
    (hs : ∀ e, f e = 0 → g e = 0) (hd : ∀ w, w ≠ t → div u v g w = div u v f w) :
    ∀ e, f e = g e := by
  classical
  obtain ⟨ρ, hρ⟩ := hr
  intro a
  by_contra ha
  let bad := Finset.univ.filter fun b => f b ≠ g b
  have hb : bad.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image bad (fun b => ρ (u b)) hb
  have hne := (Finset.mem_filter.mp he).2
  have hp : 0 < f e := (hn e).lt_of_ne fun h => hne (h.symm.trans (hs _ h.symm).symm)
  have ht : u e ≠ t := fun h => hp.ne' (hz _ h)
  have hin : (∑ b with v b = u e, g b) = ∑ b with v b = u e, f b := by
    apply Finset.sum_congr rfl
    intro b hm
    have hv := (Finset.mem_filter.mp hm).2
    symm
    by_contra h
    have lt : ρ (u b) < ρ (u e) := hv ▸ hρ b
    exact lt.not_ge (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hem : e ∈ Finset.univ.filter (fun b => u b = u e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hoff (b) (hm : b ∈ Finset.univ.filter (fun b => u b = u e)) (hb : b ≠ e) :
      f b = 0 := by
    apply le_antisymm _ (hn b)
    exact not_lt.mp fun h => hb (hu _ _ _ (Finset.mem_filter.mp hm).2 rfl h hp)
  have heq := hd _ ht
  rw [div, div, hin, Finset.sum_eq_single_of_mem e hem (fun b hm h => hs b (hoff b hm h)),
    Finset.sum_eq_single_of_mem e hem hoff] at heq
  exact hne (sub_left_inj.mp heq.symm)

/-- A single path for each positive supply reconstructs the entire confluent flow. -/
theorem paths (hr : IsRankedDAG u v) (hn : ∀ e, 0 ≤ f e)
    (hu : ∀ w, DGG.OneOut u f w) (hd : ∀ w, w ≠ t → 0 ≤ div u v f w) :
    ∃ p : ∀ i : {w // w ≠ t ∧ 0 < div u v f w}, DirectedPath u v i.val t,
      ∀ e, f e = ∑ i, div u v f i.val * (p i).flow e := by
  let I := {w // w ≠ t ∧ 0 < div u v f w}
  have get (i : I) : ∃ p : DirectedPath u v i.val t, ∀ a ∈ p.arcs, 0 < f a := by
    obtain ⟨ρ, hρ⟩ := hr
    have hin : 0 ≤ ∑ a with v a = i.val, f a := Finset.sum_nonneg fun a _ => hn a
    have ho := positive_out (u := u) hn (hin.trans_lt (sub_pos.mp i.property.2))
    obtain ⟨p, hp⟩ := (trace hρ hn hd _ ho).2
    exact ⟨p, fun a ha => (hp a ha).1⟩
  choose p hp using get
  refine ⟨p, determine hr hn hu (out_zero hr hn hd) ?_ ?_⟩
  · intro e he
    apply Finset.sum_eq_zero
    intro i _
    have hm : e ∉ (p i).arcs := fun h => (hp i e h).ne' he
    rw [((p i).flow_eq_zero_iff_not_mem _).mpr hm, Int.cast_zero, mul_zero]
  · intro w hw
    rw [div_fintype_sum u v (fun i : I => fun a => div u v f i.val * (p i).flow a)]
    simp only [DirectedPath.real_div_smul, realEndpointBalance, if_neg hw, sub_zero]
    by_cases h : 0 < div u v f w
    · let j : I := ⟨w, hw, h⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [j]
      · intro i _ hij
        exact if_neg fun hi => hij (Subtype.ext hi.symm)
    · rw [le_antisymm (not_lt.mp h) (hd _ hw)]
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg fun hi : w = i.val => h (hi.symm ▸ i.property.2)

end Msverify.Confluent
