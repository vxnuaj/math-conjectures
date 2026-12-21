import Covering.IdleChange

/-! The optional distinct-letter condition is imposed only among the
free positions that have received a letter. Outside letters are fixed. -/
open Finset Classical
noncomputable section
namespace Cube.Idle
variable {I : Type} [DecidableEq I] [Fintype I] {q l d : ℕ} [NeZero q]
    {P Q A : Cell I q} {D E : Finset I} {x y : I → Fin q}
    {e f : Fin d ↪ I}

def Good (g : Bool) (D : Finset I) (P : Cell I q) : Prop :=
  g = true → Set.InjOn (read P) ↑(D \ stars P)

def hits (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (row D x l).filter (Good g D)

def requests (g full : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (hits g D x l).filter fun P => full = true → D ⊆ live (plain P)

def anchors (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (hits g D x l).filter (anchor D)

lemma hits_row (g : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) : hits g D x l ⊆ row D x l :=
  filter_subset _ _

lemma req_hits (g full : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :
    requests g full D x l ⊆ hits g D x l := filter_subset _ _

lemma equal_support (hp : P ∈ row D x l) (h : D ⊆ live (plain P)) :
    live (plain P) = support D x := by
  refine Subset.antisymm (live_subset hp) (union_subset ?_ h)
  rw [← base_eq (row_plain hp)]
  exact fun _ hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).1

lemma good_move (he : ∀ i, i ∈ D ↔ ∃ j, e j = i)
    (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hw : cut e P = cut f Q) {g : Bool} (hg : Good g D P) : Good g E Q := by
  intro h i hi j hj h0
  change i ∈ E \ stars Q at hi
  change j ∈ E \ stars Q at hj
  obtain ⟨u,rfl⟩ := (hf i).mp (mem_sdiff.mp hi).1
  obtain ⟨w,rfl⟩ := (hf j).mp (mem_sdiff.mp hj).1
  have hx (a : Fin d) : P (e a) = Q (f a) := congrFun hw a
  have hc (a : Fin d) (ha : f a ∈ E \ stars Q) : e a ∈ D \ stars P := by
    rw [mem_sdiff,star,hx,← star]
    exact ⟨(he _).mpr ⟨a,rfl⟩,(mem_sdiff.mp ha).2⟩
  have eq : read P (e u) = read P (e w) := by simpa [read,hx] using h0
  exact congrArg f (e.injective (hg h (hc _ hi) (hc _ hj) eq))

omit [DecidableEq I] in
lemma full_move (he : ∀ i, i ∈ D ↔ ∃ j, e j = i)
    (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hw : cut e P = cut f Q) (hp : D ⊆ live (plain P)) :
    E ⊆ live (plain Q) := by
  intro i hi
  obtain ⟨j,rfl⟩ := (hf i).mp hi
  have h : P (e j) = Q (f j) := congrFun hw j
  simpa [plain,h] using hp ((he (e j)).mpr ⟨j,rfl⟩)

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}

def testsOn (v : I → V) (g full : Bool) (D : Finset I) (x : I → Fin q) (l : ℕ) :=
  (requests g full D x l).image (mark v)

lemma test_subset (g full : Bool) (h : anchor D A) (h' : anchor E A)
    (ha : A ∈ row D x l) (hb : A ∈ row E y l)
    (hc : E.card = d)
    (he : ∀ i, i ∈ D ↔ ∃ j, e j = i) (hf : ∀ i, i ∈ E ↔ ∃ j, f j = i)
    (hr : actual (lower v (plain A)) v e = actual (lower v (plain A)) v f)
    (hu : cut e A = cut f A) :
    testsOn v g full D x l ⊆ testsOn v g full E y l := by
  intro Z hZ
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hZ
  obtain ⟨hP,hf'⟩ := mem_filter.mp hP
  obtain ⟨hp,hg⟩ := mem_filter.mp hP
  have hh : cut e P ∈ (row E y l).image (cut f) := by
    rw [cut_image hc hf]
    rw [mem_layer,← card_map (f := e),cut_stars he hp,(mem_row.mp hp).1]
  obtain ⟨Q,hq,eq⟩ := mem_image.mp hh
  exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,good_move he hf eq.symm hg⟩,
    fun h0 => full_move he hf eq.symm (hf' h0)⟩,(mark_eq h h' ha hb hp hq he hf hr hu eq.symm).symm⟩

end Cube.Idle
