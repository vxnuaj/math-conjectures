import Covering.Idle

/-! A test at an all-idle anchor only needs the initial free letters
and one quotient class per free position. -/
open Finset
noncomputable section
namespace Cube.Idle
variable {I : Type} [DecidableEq I] [Fintype I] {q l d : ℕ} [NeZero q]
    {P Q A : Cell I q} {D E : Finset I} {x y : I → Fin q}
    {e f : Fin d ↪ I}

def anchor (D : Finset I) (A : Cell I q) := ∀ i ∈ D, i ∉ bottom (plain A)

lemma dirs_anchor (h : anchor D A) : dirs D (plain A) = D :=
  sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ => h _)

lemma anchor_base (h : anchor D A) (ha : A ∈ row D x l) :
    bottom (plain A) = base D (collapse ∘ x) := by
  rw [← base_eq (row_plain ha)]
  exact (sdiff_eq_self_of_disjoint (disjoint_left.mpr fun i hi hd => h i hd hi)).symm

lemma along (h : anchor D A) (ha : A ∈ row D x l) (hp : P ∈ row D x l) :
    plain P ∈ cont D (plain A) l := by
  rw [cont,dirs_anchor h,mem_row]
  refine ⟨(mem_row.mp (row_plain hp)).1,fun i hi => ?_⟩
  rw [(mem_row.mp (row_plain hp)).2 i hi]
  simp [read,(mem_row.mp (row_plain ha)).2 i hi]

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}

lemma part_label (v : I → V) (h : anchor D A) (ha : A ∈ row D x l) (hp : P ∈ row D x l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) :
    candidate (lower v (plain A)) (actual (lower v (plain A)) v e) (plain (cut e P)) =
      label v (plain P) := by
  have hc := along h ha hp
  have he' : ∀ i, i ∈ dirs D (plain A) ↔ ∃ j, e j = i := by rwa [dirs_anchor h]
  exact candidate_actual v _ _ _ _ (cont_live he' (row_plain ha) hc) (cont_agree hc) (fun _ => rfl)

omit [NeZero q] [DecidableEq V] in
lemma change (v : I → V) (ha : A ∈ row D x l) (hp : P ∈ row D x l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (c : Option (Fin q)) :
    (∑ i ∈ fiber P c, v i) + (∑ i ∈ fiber A c, v i) =
      ∑ j ∈ symmDiff (fiber (cut e P) c) (fiber (cut e A) c), v (e j) := by
  have eq : symmDiff (fiber P c) (fiber A c) =
      (symmDiff (fiber (cut e P) c) (fiber (cut e A) c)).map e := by
    ext i
    by_cases hi : i ∈ D
    · obtain ⟨j,rfl⟩ := (he _).mp hi
      simp [symmDiff_def,cut]
    have hn : ¬∃ j, e j = i := mt (he i).mpr hi
    have hs : P i = A i := ((mem_row.mp hp).2 i hi).trans ((mem_row.mp ha).2 i hi).symm
    have hn2 : ∀ j, e j ≠ i := not_exists.mp hn
    simp [symmDiff_def,hs,hn2]
    
  rw [← sum_diff,eq,sum_map]

omit [DecidableEq I] [Binary V] in
lemma projected (v : I → V) (P : Cell I q) :
    (label v P).image Prod.fst = sums v (live P) := by
  ext t
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact tagged_proj hw
  intro h
  obtain ⟨S,hS,rfl⟩ := mem_sums.mp h
  exact mem_image.mpr ⟨_,mem_sums.mpr ⟨S,hS,rfl⟩,by rw [Prod.fst_sum]; rfl⟩

lemma differences (hr : actual (lower v (plain A)) v e = actual (lower v (plain A)) v f)
    (J : Finset (Fin d)) : (∑ j ∈ J, (v (e j) + v (f j))) ∈ sums v (bottom (plain A)) := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty]; exact sums_zero ..
  | @insert j J hj ih =>
    rw [sum_insert hj]
    have h : cos (lower v (plain A)) (v (e j),0) =
        cos (lower v (plain A)) (v (f j),0) := congrFun hr j
    exact sums_add (tagged_proj (cos_iff.mp h)) ih

lemma mark_eq (h : anchor D A) (h' : anchor E A)
    (ha : A ∈ row D x l) (hb : A ∈ row E y l)
    (hp : P ∈ row D x l) (hq : Q ∈ row E y l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hr : actual (lower v (plain A)) v e = actual (lower v (plain A)) v f)
    (hu : cut e A = cut f A) (hw : cut e P = cut f Q) :
    mark v P = mark v Q := by
  have eq : label v (plain P) = label v (plain Q) := by
    rw [← part_label v h ha hp he,← part_label v h' hb hq hf,hr,hw]
  refine Prod.ext eq ?_
  funext c
  have es : sums v (live (plain P)) = sums v (live (plain Q)) := by
    rw [← projected,← projected,eq]
  simp only [mark,← es,cos_iff]
  apply sums_mono ((cont_bot (along h ha hp)).trans (fun _ h0 => (mem_sdiff.mp h0).1))
  have hh := differences hr (symmDiff (fiber (cut e P) c) (fiber (cut e A) c))
  rw [sum_add_distrib,← change v ha hp he,hw,hu,← change v hb hq hf] at hh
  rwa [add_add_add_comm,twice,add_zero] at hh

end Cube.Idle
