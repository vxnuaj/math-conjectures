import Covering.RareRecovery

/-! A test contains only a list of free cosets, old symbols and the
chosen restrictions. The large histogram is common to the anchor. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [DecidableEq V]
    [Binary V] {q l a d : ℕ} [NeZero q] {v : I → V} {x y : I → Fin q}
    {D E : Finset I} {P Q A : Cell I q} {e f : Fin d ↪ I}

lemma span_label (v : I → V) (h : anchor a D A) (ha : A ∈ row D x l) (hp : P ∈ row D x l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) :
    candidate (lower v (plain a A)) (actual (lower v (plain a A)) v e) (plain a (cut e P)) =
      label v (plain a P) := by
  have hc := along h ha hp
  have hh : dirs D (plain a A) = D :=
    sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ => h _)
  have he' : ∀ i, i ∈ dirs D (plain a A) ↔ ∃ j, e j = i := by rwa [hh]
  exact candidate_actual v _ _ _ _ (cont_live he' (row_plain a ha) hc) (cont_agree hc) (fun _ => rfl)

omit [NeZero q] [Binary V] in
lemma pair_count (W : Finset V) (b : Option (Fin q)) (U : Finset V)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hr : ∀ j, cos W (v (e j)) = cos W (v (f j))) (hw : cut e P = cut f Q) :
    (bucket v W P b U ∩ D).card = (bucket v W Q b U ∩ E).card := by
  let T := univ.filter fun j => P (e j) = b ∧ cos W (v (e j)) = U
  have eq : bucket v W P b U ∩ D = T.map e := by
    ext i
    rw [mem_inter,tick,he,mem_map]
    exact ⟨fun ⟨hp,j,hj⟩ => ⟨j,mem_filter.mpr ⟨mem_univ _,by rwa [hj]⟩,hj⟩,
      fun ⟨j,hj,hi⟩ => ⟨by rw [← hi]; exact (mem_filter.mp hj).2,j,hi⟩⟩
  have eq' : bucket v W Q b U ∩ E = T.map f := by
    ext i
    rw [mem_inter,tick,hf,mem_map]
    have hh (j : Fin d) : P (e j) = Q (f j) := congrFun hw j
    constructor
    · rintro ⟨hp,j,rfl⟩
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rwa [hh,hr]⟩,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨by rw [← hh,← hr]; exact (mem_filter.mp hj).2,j,rfl⟩
  rw [eq,eq',card_map,card_map]

omit [NeZero q] [Binary V] in
lemma bucket_eq (ha : A ∈ row D x l) (hb : A ∈ row E y l)
    (hp : P ∈ row D x l) (hq : Q ∈ row E y l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (W : Finset V) (hr : ∀ j, cos W (v (e j)) = cos W (v (f j)))
    (hu : cut e A = cut f A) (hw : cut e P = cut f Q) (b : Option (Fin q)) (U : Finset V) :
    (bucket v W P b U).card = (bucket v W Q b U).card := by
  have eq (D) (P : Cell I q) := card_sdiff_add_card_inter (bucket v W P b U) D
  have h1 := eq D P
  have h2 := eq E Q
  rw [outside hp ha,pair_count W b U he hf hr hw] at h1
  rw [outside hq hb] at h2
  have h3 := eq D A
  rw [pair_count W b U he hf hr hu] at h3
  have h4 := eq E A
  omega

lemma hist_eq (h : anchor a D A) (h' : anchor a E A)
    (ha : A ∈ row D x l) (hb : A ∈ row E y l)
    (hp : P ∈ row D x l) (hq : Q ∈ row E y l)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hr : actual (lower v (plain a A)) v e = actual (lower v (plain a A)) v f)
    (hu : cut e A = cut f A) (hw : cut e P = cut f Q) :
    hist a v P = hist a v Q := by
  have eq : label v (plain a P) = label v (plain a Q) := by
    rw [← span_label v h ha hp he,← span_label v h' hb hq hf,hr,hw]
  refine Prod.ext eq ?_
  funext b U
  apply Fin.ext
  have es : sums v (live (plain a P)) = sums v (live (plain a Q)) := by
    rw [← Idle.projected,← Idle.projected,eq]
  simp only [hist,← es]
  apply bucket_eq ha hb hp hq he hf _ _ hu hw
  intro j
  have heq : cos (lower v (plain a A)) (v (e j),0) =
      cos (lower v (plain a A)) (v (f j),0) := congrFun hr j
  have hs : bottom (plain a A) ⊆ live (plain a P) :=
    (cont_bot (along h ha hp)).trans (fun _ h0 => (mem_sdiff.mp h0).1)
  exact Idle.cos_iff.mpr (sums_mono hs (tagged_proj (Idle.cos_iff.mp heq)))

end Cube.Rare
