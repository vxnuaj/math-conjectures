import Covering.Binary

/-! Labels and local tests of the coordinate-face construction. A coset
is stored as its finite set of points. This also works for zero-dimensional
spaces and lists with repeated entries. -/
open Finset
noncomputable section
namespace Cube

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {I : Type} [DecidableEq I]

lemma sums_le {J : Type} [DecidableEq J] {v : I → V} {w : J → V}
    {A : Finset I} {B : Finset J} (h : ∀ i ∈ A, v i ∈ sums w B) :
    sums v A ⊆ sums w B := by
  intro x hx
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
  clear hx
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact sums_zero .. 
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact sums_add (h a (hs (mem_insert_self ..))) (ih ((subset_insert ..).trans hs))

def cos (U : Finset V) (x : V) := U.image (· + x)
def pool [Fintype V] (U : Finset V) := univ.image (cos U)

lemma cos_fiber {v : I → V} {B : Finset I} (x y : V) :
    cos (sums v B) y = cos (sums v B) x ↔ y ∈ cos (sums v B) x := by
  have hx (z : V) : z ∈ cos (sums v B) z := mem_image.mpr ⟨0,sums_zero ..,zero_add _⟩
  constructor
  · intro e; rw [← e]; exact hx _
  intro h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  ext a
  constructor
  · intro ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,sums_add hw hz,add_assoc ..⟩
  intro ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_,sums_add hw hz,by rw [add_assoc,← add_assoc z z,twice,zero_add]⟩

theorem pool_card [Fintype V] (v : I → V) (B : Finset I) :
    (pool (sums v B)).card * (sums v B).card = Fintype.card V := by
  let U := sums v B
  have ht : Set.MapsTo (cos U) ↑(univ : Finset V) ↑(pool U) :=
    fun x h => mem_image_of_mem _ h
  have hf : ∀ R ∈ pool U, (univ.filter fun x => cos U x = R).card = U.card := by
    intro R hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    have e : (univ.filter fun y => cos U y = cos U x) = cos U x := by
      ext y; simp only [mem_filter,mem_univ,true_and,U,cos_fiber]
    rw [e,cos,card_image_of_injective _ (add_left_injective x)]
  rw [← card_univ,card_eq_sum_card_fiberwise ht,sum_const_nat hf]

variable {q k : ℕ} [NeZero q] [Fintype I]
abbrev Label (V : Type) (q : ℕ) := Finset (V × Tags q)
def tagged (v : I → V) (P : Cell I q) (i : I) := (v i, tags q (P i))
def label (v : I → V) (P : Cell I q) := sums (tagged v P) (live P)
def lower (v : I → V) (P : Cell I q) := sums (tagged v P) (bottom P)
def Clean (v : I → V) (D : Finset I) (P : Cell I q) :=
  Indep v (live P) ∧ ∀ i ∈ D, i ∉ live P → v i ∉ sums v (live P)

variable {v : I → V} {P Q : Cell I q} {D : Finset I} {x : I → Fin q} {l : ℕ}

omit [DecidableEq V] [Binary V] [DecidableEq I] [NeZero q] [Fintype I] in
lemma tagged_indep {A : Finset I} (h : Indep v A) : Indep (tagged v P) A := by
  intro S hs he
  apply h _ hs
  simpa [Prod.fst_sum,tagged] using congrArg Prod.fst he

omit [Binary V] [DecidableEq I] [NeZero q] [Fintype I] in
lemma tagged_proj {A : Finset I} {z} (h : z ∈ sums (tagged v P) A) : z.1 ∈ sums v A := by
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp h
  exact mem_sums.mpr ⟨S,hs,by rw [Prod.fst_sum]; rfl⟩

theorem Clean.unique (h : Clean v D P) (hp : P ∈ row D x l) (hq : Q ∈ row D x l)
    (e : label v Q = label v P) : Q = P := by
  have hin : live Q ⊆ live P := by
    intro i hi
    by_cases hd : i ∈ D
    · by_contra hn
      exact h.2 i hd hn (tagged_proj (by
        change tagged v Q i ∈ label v P
        rw [← e]; exact sums_single hi))
    exact active.mpr (by rw [(mem_row.mp hp).2 i hd,← (mem_row.mp hq).2 i hd]; exact active.mp hi)
  funext i
  by_cases hi : i ∈ live P
  · have hh : tagged v P i ∈ label v Q := by rw [e]; exact sums_single hi
    obtain ⟨S,hs,he⟩ := mem_sums.mp hh
    have hev : (∑ j ∈ S, v j) = v i := by
      simpa [Prod.fst_sum,tagged] using congrArg Prod.fst he
    have eh : S = {i} := h.1.unique (hs.trans hin) (singleton_subset_iff.mpr hi)
      (by rwa [sum_singleton])
    rw [eh,sum_singleton] at he
    exact (tags q).injective (congrArg Prod.snd he)
  have hi' := mt (@hin i) hi
  simp only [active,not_not] at hi hi'
  exact hi'.trans hi.symm

def candidate (U : Label V q) (r : Fin k → Label V q) (f : Cell (Fin k) q) :=
  sums id (U ∪ (live f).biUnion (fun i => (r i).image (· + (0,tags q (f i)))))

def actual (U : Label V q) (v : I → V) (e : Fin k ↪ I) : Fin k → Label V q :=
  fun i => cos U (v (e i),0)

theorem candidate_actual (v : I → V) (A P : Cell I q) (e : Fin k ↪ I)
    (f : Cell (Fin k) q)
    (hL : live P = bottom A ∪ (live f).map e)
    (hA : ∀ i ∈ bottom A, P i = A i)
    (hF : ∀ i, P (e i) = f i) :
    candidate (lower v A) (actual (lower v A) v e) f = label v P := by
  have hu : lower v A ⊆ label v P := by
    apply sums_le
    intro i hi
    have he : tagged v A i = tagged v P i := by simp [tagged,hA i hi]
    rw [he]; exact sums_single (by rw [hL]; exact mem_union_left _ hi)
  apply Subset.antisymm
  · apply sums_le
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact hu hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hw
    change u + (v (e i),0) + (0,tags q (f i)) ∈ label v P
    rw [add_assoc,← hF]
    simpa [label,tagged,Prod.mk_add_mk] using sums_add (hu hu') (sums_single
      (v := tagged v P) (show e i ∈ live P by
        rw [hL]; exact mem_union_right _ (mem_map.mpr ⟨i,hi,rfl⟩)))
  apply sums_le
  intro i hi
  apply sums_single (v := id) (i := tagged v P i)
  rw [hL] at hi
  rcases mem_union.mp hi with hi | hi
  · apply mem_union_left
    have he : tagged v P i = tagged v A i := by simp [tagged,hA i hi]
    rw [he]; exact sums_single hi
  apply mem_union_right
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨(v (e j),0),
    mem_image.mpr ⟨0,sums_zero ..,zero_add _⟩,by simp [tagged,hF,Prod.mk_add_mk]⟩⟩

end Cube
