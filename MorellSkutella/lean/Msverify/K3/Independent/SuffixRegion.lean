/- Separate a heavy terminal from the downstream support of the light one. -/
import Msverify.K3.Independent.LatePair
import Msverify.K3.Independent.ReachHigh

namespace Msverify.K3.Independent.Suffix.Region

open Finset Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f t v w : V} {x : A → ℝ} {D b : ℝ} {C S : Finset V}

def Shut (tail head : A → V) (x : A → ℝ) (S : Finset V) : Prop :=
  ∀ e ∈ outCut tail head S, ¬0 < x e

def To (tail head : A → V) (x : A → ℝ) (s t : V) : Prop :=
  ∀ S, Shut tail head x S → s ∈ S → t ∈ S

omit [Fintype V] [DecidableEq A] in
theorem To.trans (h : To tail head x s v) (h' : To tail head x v w) : To tail head x s w :=
  fun S hh hs => h' S hh (h S hh hs)

omit [Fintype V] [DecidableEq A] in
theorem To.id (v : V) : To tail head x v v := fun _ _ h => h

omit [Fintype V] [DecidableEq A] in
theorem To.edge {e : A} (h : 0 < x e) : To tail head x (tail e) (head e) := by
  intro S hh hs
  by_contra hn
  exact hh e (mem_filter.mpr ⟨mem_univ _,hs,hn⟩) h

omit [DecidableEq A] in
theorem To.rank (h : To tail head x s t) {r : V → ℕ}
    (hr : ∀ i, r (tail i) < r (head i)) : r s ≤ r t := by
  let S := univ.filter fun v => r s ≤ r v
  have hs : Shut tail head x S := by
    intro i hi
    simp only [outCut,S,mem_filter,mem_univ,true_and,not_le] at hi
    exact ((hi.2.trans_le hi.1).asymm (hr i)).elim
  exact (mem_filter.mp (h S hs (by simp [S]))).2

omit [Fintype V] [DecidableEq A] in
theorem Shut.zero (h : Shut tail head x S) (hn : ∀ i, 0 ≤ x i) :
    ∑ i ∈ outCut tail head S, x i = 0 :=
  sum_eq_zero fun i hi => (not_lt.mp (h i hi)).antisymm (hn i)

theorem To.path (h : To tail head x s t) (hg : IsRankedDAG tail head)
    (hn : ∀ i, 0 ≤ x i) (hne : t ≠ s) :
    ∃ p : DirectedPath tail head s t, Supported x p := by
  have hz : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hn i)
  obtain ⟨p,hp⟩ := covers hg hne hn ((∑ i, x i)+1) (by linarith) (fun S hs => by
    have := sum_le_univ_sum_of_nonneg (s := inCut tail head S) hn
    exact ⟨h S hs,by linarith⟩)
  exact ⟨p,hp.1⟩

noncomputable def away (tail head : A → V) (x : A → ℝ) (t : V) : Finset V := by
  classical
  exact univ.filter fun v => ¬To tail head x v t

omit [DecidableEq A] in
theorem mem_away : v ∈ away tail head x t ↔ ¬To tail head x v t := by
  classical
  simp [away]

omit [DecidableEq A] in
theorem away_shut : Shut tail head x (away tail head x t) := by
  intro i hi hx
  obtain ⟨_,ht,hh⟩ := mem_filter.mp hi
  exact mem_away.mp ht ((To.edge hx).trans (not_not.mp (mt mem_away.mpr hh)))

omit [DecidableEq A] in
theorem not_away : t ∉ away tail head x t := fun h => mem_away.mp h (To.id _)

noncomputable def ancestors (tail head : A → V) (x : A → ℝ) (u : V) : Finset V :=
  (away tail head x u)ᶜ.erase u

omit [DecidableEq A] in
theorem mem_anc : v ∈ ancestors tail head x u ↔ v ≠ u ∧ To tail head x v u := by
  simp [ancestors,mem_away]

omit [DecidableEq A] in
theorem before_head (hg : IsRankedDAG tail head) {i : A}
    (hi : 0 < x i) (h : To tail head x (head i) u) :
    tail i ∈ ancestors tail head x u := by
  obtain ⟨r,hr⟩ := hg
  exact mem_anc.mpr ⟨fun he => ((hr i).trans_le (h.rank hr)).ne (congrArg r he),
    (To.edge hi).trans h⟩

/-- The early part includes every crossing. The late part starts at crossing heads. -/
def late (tail : A → V) (C : Finset V) (x : A → ℝ) (i : A) : ℝ :=
  if tail i ∈ C then 0 else x i

noncomputable def mass (tail head : A → V) (x : A → ℝ) (C S : Finset V) : ℝ :=
  ∑ i ∈ outCut tail head C, if head i ∈ S then x i else 0

structure Scene (tail head : A → V) (s u f t : V) (x : A → ℝ)
    (D b : ℝ) (C : Finset V) : Prop where
  dag : IsRankedDAG tail head
  nn : ∀ i, 0 ≤ x i
  bp : 0 < b
  bu : b < D
  src : s ∈ C
  uout : u ∉ C
  fout : f ∉ C
  tout : t ∉ C
  tu : t ≠ u
  next : To tail head x u t
  far : f ∈ away tail head x t
  init : ∀ i, 0 < x i → head i ∈ C → tail i ∈ C
  atU : ∀ i, 0 < x i → head i = u → tail i ∈ C
  cut : ∀ S : Finset V, ∑ v ∈ S, div tail head x v =
    (if s ∈ S then 2*D+b else 0) - (if u ∈ S then D else 0) -
      (if f ∈ S then D else 0) - (if t ∈ S then b else 0)

namespace Scene
variable (h : Scene tail head s u f t x D b C)
include h

omit [DecidableEq A] in
theorem pos : 0 < D := h.bp.trans h.bu

omit [DecidableEq A] in
theorem us : u ≠ s := fun he => h.uout (he.symm ▸ h.src)

omit [DecidableEq A] in
theorem fs : f ≠ s := fun he => h.fout (he.symm ▸ h.src)

omit [DecidableEq A] in
theorem ts : t ≠ s := fun he => h.tout (he.symm ▸ h.src)

omit [DecidableEq A] in
theorem ua : u ∉ away tail head x t := fun hu => mem_away.mp hu h.next

omit [DecidableEq A] in
theorem fu : f ≠ u := fun he => h.ua (he ▸ h.far)

omit [DecidableEq A] in
theorem enn (i : A) : 0 ≤ early tail C x i := by
  unfold early
  split
  · exact h.nn i
  exact le_rfl

omit [DecidableEq A] in
theorem lnn (i : A) : 0 ≤ late tail C x i := by
  unfold late
  split
  · exact le_rfl
  exact h.nn i

omit [DecidableEq A] in
theorem lle (i : A) : late tail C x i ≤ x i := by
  unfold late
  split
  · exact h.nn i
  exact le_rfl

omit [DecidableEq A] in
theorem mnn (S : Finset V) : 0 ≤ mass tail head x C S :=
  sum_nonneg fun i _ => by split; exact h.nn i; exact le_rfl

omit [DecidableEq A] in
theorem mono {S T : Finset V} (hs : S ⊆ T) :
    mass tail head x C S ≤ mass tail head x C T := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : head i ∈ S
  · rw [if_pos hi,if_pos (hs hi)]
  rw [if_neg hi]
  split
  · exact h.nn i
  exact le_rfl

omit [DecidableEq A] in
theorem pre (S : Finset V) : ∑ v ∈ S, div tail head (early tail C x) v =
    (if s ∈ S then 2*D+b else 0) - mass tail head x C S := by
  have eq : ∑ v ∈ S, div tail head (early tail C x) v =
      (∑ v ∈ S ∩ C, div tail head x v) - mass tail head x C S := by
    unfold div mass
    simp only [sum_sub_distrib,sum_fiberwise_eq_sum_filter]
    simp only [outCut,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [mem_inter,early]
    rcases (h.nn i).eq_or_lt with h0|hp
    · simp [← h0]
    have := h.init i hp
    by_cases ht : tail i ∈ C <;> by_cases hh : head i ∈ C <;> simp [ht,hh] at *
  rw [eq,h.cut]
  simp [h.src,h.uout,h.fout,h.tout]

omit [DecidableEq A] in
theorem post (S : Finset V) : ∑ v ∈ S, div tail head (late tail C x) v =
    mass tail head x C S - (if u ∈ S then D else 0) -
      (if f ∈ S then D else 0) - (if t ∈ S then b else 0) := by
  have eq (v) : div tail head (late tail C x) v =
      div tail head x v - div tail head (early tail C x) v := by
    have hw (i) : late tail C x i = x i - early tail C x i := by
      unfold late early
      split <;> simp
    simp only [div,hw,sum_sub_distrib]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,h.cut,h.pre]
  ring

omit [DecidableEq A] in
theorem total : mass tail head x C univ = 2*D+b := by
  have he := h.pre univ
  rw [crossing_identity] at he
  simp [outCut,inCut] at he
  linarith

omit [DecidableEq A] in
theorem mle (S : Finset V) : mass tail head x C S ≤ 2*D+b :=
  (h.mono (subset_univ S)).trans h.total.le

omit [DecidableEq A] in
theorem at_least : D ≤ mass tail head x C {u} := by
  have he := h.post {u}
  have hz : ∑ i ∈ inCut tail head {u}, late tail C x i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hm := mem_singleton.mp (mem_filter.mp hi).2.2
    rcases (h.nn i).eq_or_lt with hh|hh
    · exact ((h.lle i).trans hh.ge).antisymm (h.lnn i)
    simp [late,h.atU i hh hm]
  rw [crossing_identity,hz] at he
  simp [h.fu,h.tu] at he
  linarith [sum_nonneg (s := outCut tail head {u}) (fun i _ => h.lnn i)]

omit [DecidableEq A] in
theorem du (S : Finset V) : (if u ∈ S then D else 0) ≤ mass tail head x C S := by
  split
  · exact h.at_least.trans (h.mono (singleton_subset_iff.mpr ‹_›))
  exact h.mnn _

omit [DecidableEq A] in
theorem residual (S : Finset V) :
    mass tail head x C S - (if u ∈ S then D else 0) ≤ D+b := by
  by_cases hu : u ∈ S
  · rw [if_pos hu]
    linarith [h.mle S]
  have he : mass tail head x C S + mass tail head x C {u} ≤ 2*D+b := by
    rw [← h.total]
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hei : head i = u
    · simp [hei,hu]
    simp only [mem_univ,if_true,mem_singleton,if_neg hei,add_zero]
    split
    · exact le_rfl
    exact h.nn i
  rw [if_neg hu]
  linarith [h.at_least]

omit [DecidableEq A] in
theorem upper (i : A) : late tail C x i ≤ D+b := by
  obtain ⟨r,hr⟩ := h.dag
  let S := univ.filter fun v => r v < r (head i)
  have hi : i ∈ outCut tail head S := by simp [S,outCut,hr i]
  have hn : inCut tail head S = ∅ := by
    ext j
    simp [S,inCut]
    have := hr j
    omega
  have he := h.post S
  rw [crossing_identity,hn,sum_empty] at he
  have hl := single_le_sum (f := late tail C x) (fun j _ => h.lnn j) hi
  have hm := h.residual S
  split_ifs at he hm <;> linarith [h.bp,h.pos]

omit [DecidableEq A] in
theorem downstream (hv : v ∉ C) (hw : To tail head x v w) :
    To tail head (late tail C x) v w := by
  intro S hs hvs
  have shut : Shut tail head x (S \ C) := by
    intro i hi hp
    obtain ⟨_,ht,hh⟩ := mem_filter.mp hi
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    have hh' : head i ∉ S := fun hm => hh (mem_sdiff.mpr ⟨hm,fun he => hn (h.init i hp he)⟩)
    exact hs i (mem_filter.mpr ⟨mem_univ _,ht,hh'⟩) (by simpa [late,hn] using hp)
  exact (mem_sdiff.mp (hw _ shut (mem_sdiff.mpr ⟨hvs,hv⟩))).1

omit [DecidableEq A] in
theorem to_light : To tail head (late tail C x) u t := h.downstream h.uout h.next

omit [DecidableEq A] in
theorem safe_shut : Shut tail head (late tail C x) (away tail head x t) :=
  fun i hi hp => away_shut i hi (hp.trans_le (h.lle i))

omit [DecidableEq A] in
theorem safe_mass : mass tail head x C (away tail head x t) ≤ D := by
  have he := h.post (away tail head x t)
  rw [crossing_identity,h.safe_shut.zero h.lnn,if_neg h.ua,if_pos h.far,if_neg not_away] at he
  linarith [sum_nonneg (s := inCut tail head (away tail head x t)) (fun i _ => h.lnn i)]

omit [DecidableEq A] in
theorem late_bound {S : Finset V} (hs : Shut tail head (late tail C x) S) :
    ∑ i ∈ inCut tail head S, late tail C x i ≤ D+b := by
  have he := h.post S
  rw [crossing_identity,hs.zero h.lnn] at he
  have hm := h.du S
  split_ifs at he hm <;> linarith [h.bp,h.pos]

omit [DecidableEq A] in
theorem heavy_edge {S : Finset V} (hs : Shut tail head (late tail C x) S)
    {i : A} (hi : i ∈ inCut tail head S) (hp : D < late tail C x i) :
    t ∈ S := by
  have he := h.post S
  have hl := single_le_sum (f := late tail C x) (fun j _ => h.lnn j) hi
  by_contra ht
  rw [crossing_identity,hs.zero h.lnn,if_neg ht] at he
  have hm := h.du S
  split_ifs at he hm <;> linarith [h.pos]

omit [DecidableEq A] in
theorem safe_bound (i : A) (hi : tail i ∈ away tail head x t) :
    late tail C x i ≤ D := by
  by_contra! hp
  obtain ⟨r,hr⟩ := h.dag
  let W := away tail head x t ∩ (univ.filter fun v => r (head i) ≤ r v)
  have hw : Shut tail head (late tail C x) W := by
    intro j hj hjp
    obtain ⟨_,ht,hh⟩ := mem_filter.mp hj
    obtain ⟨ht,hr'⟩ := mem_inter.mp ht
    have hx : head j ∈ away tail head x t := Classical.byContradiction fun hn =>
      h.safe_shut j (mem_filter.mpr ⟨mem_univ _,ht,hn⟩) hjp
    exact hh (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hr').2.trans (hr j).le⟩⟩)
  have hh : head i ∈ away tail head x t := Classical.byContradiction fun hn =>
    h.safe_shut i (mem_filter.mpr ⟨mem_univ _,hi,hn⟩) (h.pos.trans hp)
  have he : i ∈ inCut tail head W := by simp [W,inCut,hi,hh,hr i]
  exact not_away (mem_inter.mp (h.heavy_edge hw he hp)).1


omit [DecidableEq A] in
theorem both_mass {S : Finset V} (hu : u ∈ S) (ha : away tail head x t ⊆ S) :
    mass tail head x C {u} + mass tail head x C (away tail head x t) ≤ mass tail head x C S := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : head i = u
  · simp [hi,h.ua,hu]
  simp only [mem_singleton,if_neg hi,zero_add]
  by_cases hx : head i ∈ away tail head x t
  · rw [if_pos hx,if_pos (ha hx)]
  rw [if_neg hx]
  split
  · exact h.nn i
  exact le_rfl

omit [DecidableEq A] in
theorem heavy_forced
    (hm : D+b ≤ mass tail head x C {u} + mass tail head x C (away tail head x t))
    {S : Finset V} (hs : Shut tail head (late tail C x) S)
    {i : A} (hi : i ∈ inCut tail head S) (hp : D < late tail C x i) :
    u ∉ S := by
  intro hu
  let T := S ∪ away tail head x t
  have ht : Shut tail head (late tail C x) T := by
    intro j hj hx
    obtain ⟨_,hjt,hjh⟩ := mem_filter.mp hj
    rcases mem_union.mp hjt with hh|hh
    · exact hs j (mem_filter.mpr ⟨mem_univ _,hh,fun he => hjh (mem_union_left _ he)⟩) hx
    exact h.safe_shut j (mem_filter.mpr ⟨mem_univ _,hh,fun he => hjh (mem_union_right _ he)⟩) hx
  have hu' : u ∈ T := mem_union_left _ hu
  have hf' : f ∈ T := mem_union_right _ h.far
  have ht' : t ∈ T := h.to_light _ ht hu'
  have hi' : i ∈ inCut tail head T := by
    obtain ⟨_,ht,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_union.mp he).elim ht
      (fun ha => hp.not_ge (h.safe_bound i ha)),mem_union_left _ hh⟩
  have he := h.post T
  rw [crossing_identity,ht.zero h.lnn,if_pos hu',if_pos hf',if_pos ht'] at he
  have hx := hm.trans (h.both_mass hu' (subset_union_right))
  linarith [single_le_sum (f := late tail C x) (fun j _ => h.lnn j) hi']

/-- One light continuation suffices to meet all lower bounds in the
late part. Its arcs are disjoint from the region away from t. -/
theorem thread
    (hm : D+b ≤ mass tail head x C {u} + mass tail head x C (away tail head x t)) :
    ∃ R : DirectedPath tail head u t, Supported (late tail C x) R ∧
      (∀ i, D < late tail C x i → R.flow i = 1) ∧
      (∀ i, tail i ∈ away tail head x t → R.flow i = 0) := by
  let z := late tail C x
  let L (i : A) : ℤ := if D < z i then 1 else 0
  let U (i : A) : ExtendedUpper := if 0 < z i then none else some 0
  have vl : ExtendedBoundsValid L U := by
    intro i
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn
    by_cases hi : 0 < z i
    · simp [U,hi] at hn
    have hn' : ¬D < z i := fun he => hi (h.pos.trans he)
    simp [U,hi] at hn
    simp [L,hn',← hn]
  have cut : ExtendedHoffmanCutCondition tail head L U (endpointBalance u t 1) := by
    intro S
    by_cases hh : ∃ i ∈ outCut tail head S, 0 < z i
    · obtain ⟨i,hi,hx⟩ := hh
      exact Or.inl ⟨i,hi,if_pos hx⟩
    right
    have hs : Shut tail head z S := fun i hi hp => hh ⟨i,hi,hp⟩
    have zero : ∑ i ∈ outCut tail head S, (U i).getD 0 = 0 :=
      sum_eq_zero fun i hi => by simp [U,hs i hi]
    rw [zero,sum_endpointBalance]
    by_cases hex : ∃ i ∈ inCut tail head S, D < z i
    · obtain ⟨i,hi,hx⟩ := hex
      have hb : (∑ j ∈ inCut tail head S, (L j : ℝ)) * D < 2*D := by
        rw [sum_mul]
        refine lt_of_le_of_lt (sum_le_sum (g := z) fun j _ => ?_)
          ((h.late_bound hs).trans_lt (by linarith [h.bu]))
        by_cases hj : D < z j
        · simpa [L,hj] using hj.le
        simpa [L,hj,z] using h.lnn j
      have hle : ∑ j ∈ inCut tail head S, L j < 2 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ h.pos).mp hb
      rw [if_neg (h.heavy_forced hm hs hi hx),if_pos (h.heavy_edge hs hi hx)]
      omega
    have h0 : ∑ i ∈ inCut tail head S, L i = 0 :=
      sum_eq_zero fun i hi => if_neg (fun hn => hex ⟨i,hi,hn⟩)
    rw [h0]
    have := h.to_light S hs
    split_ifs <;> first | omega | tauto
  obtain ⟨N,hN,hd⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨R,hR⟩ := exists_directedPath_eq_integerUnitFlow tail head h.tu h.dag N
    (fun i => (vl i).1.trans (hN i).1) hd
  have hr : Supported z R := by
    intro i hi
    by_contra hh
    have := (hN i).2 0 (if_neg hh)
    rw [hR,hi] at this
    omega
  refine ⟨R,hr,fun i hi => ?_,fun i hi => ?_⟩
  · have hl := (hN i).1
    exact (R.flow_le_one i).antisymm (by simpa [L,hi,hR,z] using hl)
  refine (R.flow_eq_zero_or_one i).resolve_right fun he => ?_
  have hh : head i ∈ away tail head x t := Classical.byContradiction fun hn =>
    h.safe_shut i (mem_filter.mpr ⟨mem_univ _,hi,hn⟩) (hr i he)
  exact not_away (Detour.closed_suffix h.dag R hr
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
      ((R.flow_eq_one_iff_mem i).mp he))) _ h.safe_shut hh)

end Scene
end Msverify.K3.Independent.Suffix.Region
