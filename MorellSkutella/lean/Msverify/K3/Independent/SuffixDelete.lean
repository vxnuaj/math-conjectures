/- In the complementary mass regime, delete entries at the heavy
terminal and thread every large arc on what remains. -/
import Msverify.K3.Independent.SuffixPair

namespace Msverify.K3.Independent.Suffix.Region

open Finset Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f t v w : V} {x : A → ℝ} {D b : ℝ} {C S : Finset V}

def skip (head : A → V) (u : V) (x : A → ℝ) (i : A) : ℝ :=
  if head i = u then 0 else x i

noncomputable def mark (D b : ℝ) (x : A → ℝ) (i : A) : ℤ :=
  if D+b ≤ x i then 1 else 0

noncomputable def enter (tail head : A → V) (S : Finset V) (x : A → ℝ) : ℝ :=
  ∑ i ∈ inCut tail head S, x i

omit [Fintype V] [DecidableEq A] in
theorem mark_bound {y : A → ℝ} (hb : 0 < D+b) (hy : ∀ i, 0 ≤ y i)
    (ht : enter tail head S y < 2*(D+b))
    (hu : ∀ i ∈ inCut tail head S, D+b ≤ x i → D+b ≤ y i) :
    ∑ i ∈ inCut tail head S, mark D b x i ≤ 1 := by
  have hh : (∑ i ∈ inCut tail head S, (mark D b x i : ℝ)) * (D+b) < 2*(D+b) := by
    rw [sum_mul]
    refine lt_of_le_of_lt (sum_le_sum (fun i hi => ?_)) ht
    by_cases hx : D+b ≤ x i
    · simpa [mark,hx] using hu i hi hx
    simpa [mark,hx] using hy i
  have hi : ∑ i ∈ inCut tail head S, mark D b x i < 2 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hb).mp hh
  omega

namespace Scene
variable (h : Scene tail head s u f t x D b C)
include h

omit [DecidableEq A] in
theorem mass_u {S : Finset V} (hu : u ∉ S) :
    mass tail head x C S + mass tail head x C {u} ≤ 2*D+b := by
  rw [← h.total]
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : head i = u
  · simp [hi,hu]
  simp only [mem_univ,if_true,mem_singleton,if_neg hi,add_zero]
  split <;> first | exact le_rfl | exact h.nn _

omit [DecidableEq A] in
theorem incoming_bound (i) (hi : head i = u) : x i ≤ mass tail head x C {u} := by
  rcases (h.nn i).eq_or_lt with hz|hp
  · rw [← hz]
    exact h.mnn _
  have hc : i ∈ outCut tail head C := mem_filter.mpr
    ⟨mem_univ _,h.atU i hp hi,hi.symm ▸ h.uout⟩
  have hh := single_le_sum (f := fun j => if head j ∈ ({u} : Finset V) then x j else 0)
    (fun j _ => by split; exact h.nn j; exact le_rfl) hc
  rwa [if_pos (mem_singleton.mpr hi)] at hh

omit [DecidableEq A] in
theorem late_shut (hs : Shut tail head (skip head u x) S) :
    Shut tail head (late tail C x) S := by
  intro i hi hp
  have hx := hp.trans_le (h.lle i)
  have hn : head i ≠ u := fun he => by simp [late,h.atU i hx he] at hp
  exact hs i hi (by simpa [skip,hn] using hx)

omit [DecidableEq A] in
theorem exits (hs : Shut tail head (skip head u x) S) :
    ∑ i ∈ outCut tail head S, early tail C x i ≤
      if u ∈ S then 0 else mass tail head x C {u} := by
  classical
  have he (i) (hi : i ∈ outCut tail head S) (hp : 0 < early tail C x i) :
      i ∈ outCut tail head C ∧ head i = u ∧ u ∉ S := by
    have hc : tail i ∈ C := Classical.byContradiction fun hn => by simp [early,hn] at hp
    have hx : head i = u := by
      by_contra hn
      exact hs i hi (by simpa [skip,hn,early,hc] using (show 0 < early tail C x i from hp))
    exact ⟨mem_filter.mpr ⟨mem_univ _,hc,hx.symm ▸ h.uout⟩,hx,hx ▸ (mem_filter.mp hi).2.2⟩
  by_cases hu : u ∈ S
  · rw [if_pos hu]
    exact sum_nonpos (fun i hi => not_lt.mp fun hp => (he i hi hp).2.2 hu)
  rw [if_neg hu]
  let w (i : A) := if head i = u then x i else 0
  have hm : mass tail head x C {u} = ∑ i ∈ outCut tail head C, w i := by
    simp [mass,w]
  rw [hm]
  have hz : ∑ i ∈ outCut tail head S, early tail C x i =
      ∑ i ∈ (outCut tail head S) ∩ (outCut tail head C), early tail C x i :=
    (sum_subset inter_subset_left (fun i hi hn =>
      (not_lt.mp fun hp => hn (mem_inter.mpr ⟨hi,(he i hi hp).1⟩)).antisymm (h.enn i))).symm
  rw [hz]
  refine le_trans (sum_le_sum (g := w) (fun i hi => ?_))
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => ?_))
  · have hs := (mem_inter.mp hi).1
    have hc := (mem_filter.mp (mem_inter.mp hi).2).2.1
    rcases (h.enn i).eq_or_lt with hz|hp
    · rw [← hz]
      unfold w
      split <;> first | exact le_rfl | exact h.nn _
    simp [early,w,hc,(he i hs hp).2.1]
  unfold w
  split <;> first | exact le_rfl | exact h.nn _

omit [DecidableEq A] in
theorem early_in (hs : Shut tail head (skip head u x) S) :
    enter tail head S (early tail C x) + (if s ∈ S then 2*D+b else 0) ≤
      mass tail head x C S + (if u ∈ S then 0 else mass tail head x C {u}) := by
  have he := h.pre S
  rw [crossing_identity] at he
  unfold enter
  linarith [h.exits hs]

omit [DecidableEq A] in
theorem late_in (hs : Shut tail head (skip head u x) S) :
    enter tail head S (late tail C x) + mass tail head x C S =
      (if u ∈ S then D else 0) + (if f ∈ S then D else 0) + (if t ∈ S then b else 0) := by
  have he := h.post S
  rw [crossing_identity,(h.late_shut hs).zero h.lnn] at he
  unfold enter
  linarith

omit [DecidableEq A] in
theorem missed_mass (hs : Shut tail head (skip head u x) S) (ht : t ∉ S) :
    mass tail head x C S ≤ mass tail head x C (away tail head x t) := by
  refine sum_le_sum (fun i hi => ?_)
  by_cases hh : head i ∈ S
  · have ha : head i ∈ away tail head x t :=
      mem_away.mpr fun hr => ht (h.downstream (mem_filter.mp hi).2.2 hr S (h.late_shut hs) hh)
    rw [if_pos hh,if_pos ha]
  rw [if_neg hh]
  split <;> first | exact le_rfl | exact h.nn _

omit [DecidableEq A] in
theorem mark_cut (hm : mass tail head x C {u} + mass tail head x C (away tail head x t) < D+b)
    (hs : Shut tail head (skip head u x) S) :
    (∑ v ∈ S, endpointBalance s t 1 v : ℤ) ≤
      0 - ∑ i ∈ inCut tail head S, mark D b x i := by
  let E := enter tail head S (early tail C x)
  let L := enter tail head S (late tail C x)
  have hp := h.early_in hs
  have hl := h.late_in hs
  have hm' : mass tail head x C {u} < D+b := by linarith [h.mnn (away tail head x t)]
  have hu := h.du S
  have htotal : mass tail head x C S + (if u ∈ S then 0 else mass tail head x C {u}) ≤
      2*D+b := by
    split
    · simpa using h.mle S
    exact h.mass_u ‹_›
  have hE : E ≤ 2*D+b := by
    unfold E
    split_ifs at hp htotal <;> linarith [h.bp,h.pos]
  have hL : L ≤ D+b := h.late_bound (h.late_shut hs)
  have hnn : 0 ≤ E := sum_nonneg (fun i _ => h.enn i)
  have before (i) (hi : i ∈ inCut tail head S) (hc : tail i ∈ C) : x i ≤ E := by
    have he := single_le_sum (f := early tail C x) (fun j _ => h.enn j) hi
    simpa only [E,enter,early,if_pos hc] using he
  have after (i) (hi : i ∈ inCut tail head S) (hc : tail i ∉ C) : x i ≤ L := by
    have he := single_le_sum (f := late tail C x) (fun j _ => h.lnn j) hi
    simpa only [L,enter,late,if_neg hc] using he
  have hz (he : E < D+b) (hl' : L < D+b) : ∑ i ∈ inCut tail head S, mark D b x i = 0 := by
    refine sum_eq_zero fun i hi => if_neg fun hn => ?_
    by_cases hc : tail i ∈ C
    · exact he.not_ge (hn.trans (before i hi hc))
    exact hl'.not_ge (hn.trans (after i hi hc))
  have hw : 0 < D+b := add_pos h.pos h.bp
  rw [sum_endpointBalance]
  change E + _ ≤ _ at hp
  change L + _ = _ at hl
  by_cases ht : t ∈ S
  · rw [if_pos ht] at hl ⊢
    by_cases hs' : s ∈ S
    · rw [if_pos hs'] at hp ⊢
      have hli : L < D+b := by
        split_ifs at hl hp hu <;> linarith [h.bp,h.pos,h.bu]
      rw [hz (by linarith) hli]
      omega
    rw [if_neg hs'] at hp ⊢
    suffices ∑ i ∈ inCut tail head S, mark D b x i ≤ 1 by omega
    rcases hL.eq_or_lt with heq|hlt
    · have hlow : E < D+b := by
        split_ifs at hl hp hu <;> linarith [h.bp,h.pos]
      apply mark_bound (y := late tail C x) hw h.lnn (show L < 2*(D+b) by linarith)
      intro i hi hx
      have hn : tail i ∉ C := fun hc => hlow.not_ge (hx.trans (before i hi hc))
      simpa [late,hn] using hx
    apply mark_bound (y := early tail C x) hw h.enn (show E < 2*(D+b) by linarith [h.bp])
    intro i hi hx
    have hc : tail i ∈ C := Classical.byContradiction fun hn =>
      hlt.not_ge (hx.trans (after i hi hn))
    simpa [early,hc] using hx
  have hun : u ∉ S := fun h' => ht (h.to_light S (h.late_shut hs) h')
  rw [if_neg hun] at hp hu hl
  rw [if_neg ht] at hl ⊢
  have hs' : s ∉ S := by
    intro hh
    rw [if_pos hh] at hp
    linarith [h.missed_mass hs ht,h.pos]
  rw [if_neg hs'] at hp ⊢
  have hli : L < D+b := by split at hl <;> linarith [h.bp,h.pos]
  rw [hz (by linarith [h.missed_mass hs ht]) hli]

/-- The alternative to collecting enough safe mass is to omit u
while keeping all large arcs. -/
theorem delete (hm : mass tail head x C {u} + mass tail head x C (away tail head x t) < D+b) :
    ∃ p : DirectedPath tail head s t, Supported x p ∧
      (∀ i, D+b ≤ x i → p.flow i = 1) ∧ u ∉ s :: p.arcs.map head := by
  let U (i : A) : ExtendedUpper := if 0 < skip head u x i then none else some 0
  have vl : ExtendedBoundsValid (mark D b x) U := by
    intro i
    refine ⟨by unfold mark; split <;> decide,?_⟩
    intro n hn
    by_cases hi : 0 < skip head u x i
    · simp [U,hi] at hn
    have hz : ¬D+b ≤ x i := by
      intro hx
      have hne : head i ≠ u := fun he => by
        linarith [h.incoming_bound i he,h.mnn (away tail head x t)]
      exact hi (by simpa [skip,hne] using ((add_pos h.pos h.bp).trans_le hx))
    simp [U,hi] at hn
    simp [mark,hz,← hn]
  have cut : ExtendedHoffmanCutCondition tail head (mark D b x) U (endpointBalance s t 1) := by
    intro S
    by_cases hh : ∃ i ∈ outCut tail head S, 0 < skip head u x i
    · obtain ⟨i,hi,hx⟩ := hh
      exact Or.inl ⟨i,hi,if_pos hx⟩
    right
    have hs : Shut tail head (skip head u x) S := fun i hi hp => hh ⟨i,hi,hp⟩
    have zero : ∑ i ∈ outCut tail head S, (U i).getD 0 = 0 :=
      sum_eq_zero fun i hi => by simp [U,hs i hi]
    rw [zero]
    exact h.mark_cut hm hs
  obtain ⟨N,hN,hd⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨p,hp⟩ := exists_directedPath_eq_integerUnitFlow tail head h.ts h.dag N
    (fun i => (vl i).1.trans (hN i).1) hd
  have hr : Supported (skip head u x) p := by
    intro i hi
    by_contra hh
    have := (hN i).2 0 (if_neg hh)
    rw [hp,hi] at this
    omega
  refine ⟨p,fun i hi => ?_,fun i hi => ?_,?_⟩
  · have hx := hr i hi
    unfold skip at hx
    split at hx <;> first | exact hx | linarith
  · have hl := (hN i).1
    exact (p.flow_le_one i).antisymm (by simpa [mark,hi,hp] using hl)
  intro hv
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ((List.mem_cons.mp hv).resolve_left h.us)
  have := hr i ((p.flow_eq_one_iff_mem i).mpr hi)
  simp [skip,he] at this

end Scene
end Msverify.K3.Independent.Suffix.Region
