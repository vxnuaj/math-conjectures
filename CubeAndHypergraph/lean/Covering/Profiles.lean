import Covering.Protection

/-! Proper images of products. A profile is realized by coloring one factor,
using vertices as color names. Its multiplicity is the size of an edge fiber.
The formula below minimizes directly over tuples of such realizations. -/
open Finset
namespace Covers.Product
noncomputable section
open Classical

variable {V W C I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

def colors (A : ∀ i, E i → Finset W) (f : I → W → C) (i : I) (j : E i) :=
  (A i j).val.map (f i)

def valid (A : ∀ i, E i → Finset W) (f : I → W → C) :=
  ∀ i x, (colors A f i x).Nodup

def tuple (A : ∀ i, E i → Finset W) (f : I → W → C) (e : ∀ i, E i) :=
  fun i => colors A f i (e i)

def tensor (A : ∀ i, E i → Finset W) (z : ℝ) (f : I → W → W) :=
  Cap.score z (tuple A f)

def join (f : I → W → C) (x : I × W) := (x.1, f x.1 x.2)

variable (A : ∀ i, E i → Finset W)

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma joined (f : I → W → C) (hf : valid A f) (e : ∀ i, E i) :
    (lab A (join f) e).Nodup := by
  let G : ∀ i, E i → Finset C := fun i j => ⟨_,hf i j⟩
  have eq : lab A (join f) e = Blocks.part (localLabel G id) univ e := by
    refine sum_congr rfl fun i _ => ?_
    change _ = ((A i (e i)).val.map (f i)).map (Prod.mk i)
    rw [Multiset.map_map]
    rfl
  rw [eq]
  exact simple G univ e

omit [Fintype W] [DecidableEq W] [∀ i, Fintype (E i)] in
lemma localValid (f : I × W → C) (hf : ∀ e, (lab A f e).Nodup) :
    valid A (fun i w => f (i,w)) := by
  intro i j
  let e := Function.update (Classical.arbitrary (∀ i, E i)) i j
  have u := hf e
  unfold lab at u
  rw [← add_sum_erase _ _ (mem_univ i), Multiset.nodup_add] at u
  simpa [e,colors] using u.1

omit [Fintype W] [DecidableEq W] [∀ i, Nonempty (E i)] in
lemma extract (f : I × W → C) (hf : ∀ e, (lab A f e).Nodup) (i : I) (e : ∀ i, E i) :
    (lab A f e).filter (fun c => ∃ j, c ∈ localLabel A f i j) =
      localLabel A f i (e i) := by
  let U (e : ∀ i, E i) (k) := localLabel A f k (e k)
  change (∑ k, U e k).filter _ = _
  rw [← add_sum_erase _ _ (mem_univ i), Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr (fun _ hc => ⟨e i,hc⟩), Multiset.filter_eq_nil.mpr,add_zero]
  intro c hc he
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk,hc⟩ := Multiset.mem_sum.mp hc
  let w := Function.update e i j
  have hh : (∑ x, U w x).Nodup := hf w
  rw [← add_sum_erase _ _ (mem_univ i), Multiset.nodup_add] at hh
  have h1 : c ∈ U w i := by simpa [U,w] using hj
  have h2 : c ∈ U w k := by
    simpa [U,w,Function.update_of_ne (mem_erase.mp hk).1] using hc
  exact Multiset.disjoint_left.mp hh.2.2 h1 (Multiset.mem_sum.mpr ⟨k,hk,h2⟩)

omit [Fintype W] [DecidableEq W] [∀ i, Nonempty (E i)] in
lemma lab_eq_iff (f : I × W → C) (hf : ∀ e, (lab A f e).Nodup)
    (x y : ∀ i, E i) :
    lab A f x = lab A f y ↔ ∀ i, localLabel A f i (x i) = localLabel A f i (y i) := by
  constructor
  · intro h i
    rw [← extract A f hf i x, ← extract A f hf i y,h]
  · intro h
    exact sum_congr rfl fun i _ => h i

omit [Fintype W] [DecidableEq W] [∀ i, Nonempty (E i)] in
lemma join_eq_iff (f : I → W → C) (hf : valid A f) (x y : ∀ i, E i) :
    lab A (join f) x = lab A (join f) y ↔ tuple A f x = tuple A f y := by
  rw [lab_eq_iff A _ (joined A f hf),funext_iff]
  apply forall_congr'
  intro i
  have he (a : E i) :
      localLabel A (join f) i a = (colors A f i a).map (Prod.mk i) := by
    unfold colors
    rw [Multiset.map_map]
    rfl
  rw [he,he,(Multiset.map_injective (show Function.Injective (Prod.mk i : C → I × C)
    from fun _ _ h => congrArg Prod.snd h)).eq_iff]
  rfl

omit [Fintype W] [DecidableEq W] [∀ i, Nonempty (E i)] in
lemma tag_inj (inj : ∀ i, Function.Injective (A i)) : Function.Injective (lab A id) := by
  intro x y he
  have hv : ∀ e, (lab A id e).Nodup := fun e => simple A univ e
  funext i
  have eq := (lab_eq_iff A id hv x y).mp he i
  exact inj i (Finset.val_injective ((Multiset.map_injective
    (show Function.Injective (Prod.mk i : W → I × W) from fun _ _ h => congrArg Prod.snd h)) eq))

omit [Fintype W] [DecidableEq W] in
lemma rename (f : I × W → C) (hf : ∀ e, (lab A f e).Nodup) :
    ∃ g : I → W → W, valid A g ∧
      ∀ x y, lab A f x = lab A f y ↔ tuple A g x = tuple A g y := by
  let g := fun i w => Classical.choose
    (show ∃ v, f (i,v) = f (i,w) from ⟨w,rfl⟩)
  have rep (i w) : f (i,g i w) = f (i,w) := Classical.choose_spec
    (show ∃ v, f (i,v) = f (i,w) from ⟨w,rfl⟩)
  have back (i j) : (colors A g i j).map (fun w => f (i,w)) = localLabel A f i j := by
    unfold colors
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => rep i w
  refine ⟨g,?_,?_⟩
  · intro i j
    apply Multiset.Nodup.of_map (fun w => f (i,w))
    rw [back]
    exact localValid A f hf i j
  intro x y
  rw [lab_eq_iff A f hf,funext_iff]
  apply forall_congr'
  intro i
  change _ ↔ colors A g i (x i) = colors A g i (y i)
  constructor
  · intro he
    let encode := fun c => if h : ∃ w, f (i,w) = c then some (Classical.choose h) else none
    have eq (j) : (localLabel A f i j).map encode = (colors A g i j).map some := by
      unfold localLabel colors
      rw [Multiset.map_map,Multiset.map_map]
      apply Multiset.map_congr rfl
      intro w _
      simp only [Function.comp_apply, encode, dif_pos (show ∃ v, f (i,v) = f (i,w) from ⟨w,rfl⟩)]
      rfl
    apply Multiset.map_injective (Option.some_injective W)
    rw [← eq,← eq,he]
  · intro he
    rw [← back,← back,he]

def allValid : Finset (I → W → W) := univ.filter (valid A)

omit [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma valid_id : valid A (fun _ => id) := by
  intro i j
  exact Multiset.Nodup.map Function.injective_id (A i j).nodup

omit [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] in
lemma valid_ne : (allValid A).Nonempty :=
  ⟨_,mem_filter.mpr ⟨mem_univ _,valid_id A⟩⟩

def minimizer (z : ℝ) := Classical.choose (exists_min_image (allValid A) (tensor A z) (valid_ne A))

/-- Minimum capped multiplicity over independent choices of factor colorings. -/
def L (z : ℝ) := tensor A z (minimizer A z)

omit [∀ i, Nonempty (E i)] in
lemma optimizer (z : ℝ) : valid A (minimizer A z) ∧
    ∀ g : I → W → W, valid A g → L A z ≤ tensor A z g := by
  obtain ⟨h,h'⟩ := Classical.choose_spec (exists_min_image (allValid A) (tensor A z) (valid_ne A))
  exact ⟨(mem_filter.mp h).2,fun g hg => h' g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

lemma floor_L (z : ℝ) : floorScore A z (L A z) := by
  intro K dc f hf
  obtain ⟨g,hg,h⟩ := rename A f hf
  rw [Cap.score_congr z h]
  exact (optimizer A z).2 g hg

omit [∀ i, Nonempty (E i)] in
lemma L_realized (z : ℝ) :
    ∃ f : I × W → I × W, (∀ e, (lab A f e).Nodup) ∧ Cap.score z (lab A f) = L A z :=
  ⟨_, joined A _ (optimizer A z).1, Cap.score_congr z (join_eq_iff A _ (optimizer A z).1)⟩

lemma L_ge {z : ℝ} (h : 1 ≤ z * Fintype.card (∀ i, E i)) : 1 ≤ L A z :=
  Cap.score_ge_one _ h

omit [∀ i, Nonempty (E i)] in
lemma L_le (z : ℝ) : L A z ≤ z * Fintype.card (∀ i, E i) := Cap.score_le _ _

omit [∀ i, Nonempty (E i)] in
lemma L_mono {z w : ℝ} (h : z ≤ w) : L A z ≤ L A w := by
  apply ((optimizer A z).2 _ (optimizer A w).1).trans
  exact Cap.score_mono h _

/- The product form of the multiplicity of a tuple. -/
omit [Fintype W] [∀ i, Nonempty (E i)] in
theorem fiber_prod (g : I → W → W) (x : I → Multiset W) :
    (Cap.fiber (tuple A g) x).card = ∏ i, (Cap.fiber (colors A g i) (x i)).card := by
  rw [← Fintype.card_piFinset (fun i => Cap.fiber (colors A g i) (x i))]
  congr 1
  ext e
  simp [Fintype.mem_piFinset,tuple,funext_iff]

omit [Fintype W] [∀ i, Nonempty (E i)] in
lemma tuple_image (g : I → W → W) :
    univ.image (tuple A g) = Fintype.piFinset (fun i => univ.image (colors A g i)) := by
  ext x
  simp only [mem_image,mem_univ,true_and,Fintype.mem_piFinset]
  constructor
  · rintro ⟨e,rfl⟩ i
    exact ⟨e i,rfl⟩
  · intro h
    choose e he using h
    exact ⟨e,funext he⟩

omit [Fintype W] [∀ i, Nonempty (E i)] in
theorem profile_formula (g : I → W → W) (z : ℝ) :
    tensor A z g =
    ∑ x ∈ Fintype.piFinset (fun i => univ.image (colors A g i)),
      min (z * ∏ i, ((Cap.fiber (colors A g i) (x i)).card : ℝ)) 1 := by
  simp only [tensor,Cap.score,tuple_image,Cap.term,fiber_prod,Nat.cast_prod]
