import Covering.Cells
import Mathlib.Data.ZMod.Basic

/-! Binary spaces via subset sums. Only the exponent-two identity
and the cardinalities of the two ambient spaces enter the proof. -/

open Finset
noncomputable section
namespace Cube

class Binary (V : Type) [AddCommGroup V] : Prop where
  twice : ∀ x : V, x + x = 0

export Binary (twice)
attribute [simp] twice

abbrev Bits (r : ℕ) := Fin r → ZMod 2

instance {r : ℕ} : Binary (Bits r) where
  twice x := by
    have h : ∀ z : ZMod 2, z + z = 0 := by decide +kernel
    funext i
    exact h (x i)

@[simp] lemma bits_card (r : ℕ) : Fintype.card (Bits r) = 2^r := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

abbrev Tags (q : ℕ) := Bits (Nat.log 2 q + 1)

def tags (q : ℕ) : Option (Fin q) ↪ Tags q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option,Fintype.card_fin,bits_card]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q))

variable {I V T : Type} [DecidableEq I] [AddCommGroup V] [DecidableEq V] [Binary V]
    [AddCommGroup T] [DecidableEq T] [Binary T]

instance : Binary (V × T) where
  twice x := Prod.ext (twice x.1) (twice x.2)

def Indep (v : I → V) (A : Finset I) :=
  ∀ S ⊆ A, (∑ i ∈ S, v i) = 0 → S = ∅

def sums (v : I → V) (A : Finset I) : Finset V :=
  A.powerset.image (fun S => ∑ i ∈ S, v i)

variable {v : I → V} {A B : Finset I} {x y : V}

omit [DecidableEq I] [Binary V] in
lemma mem_sums : x ∈ sums v A ↔ ∃ S ⊆ A, (∑ i ∈ S, v i) = x := by
  simp [sums]

omit [DecidableEq I] [Binary V] in
lemma sums_zero (v : I → V) (A : Finset I) : 0 ∈ sums v A :=
  mem_sums.mpr ⟨∅,empty_subset _,sum_empty⟩

omit [DecidableEq I] [Binary V] in
lemma sums_single {i} (h : i ∈ A) : v i ∈ sums v A :=
  mem_sums.mpr ⟨{i},singleton_subset_iff.mpr h,sum_singleton _ _⟩

omit [DecidableEq I] [Binary V] in
lemma sums_mono (h : A ⊆ B) : sums v A ⊆ sums v B := by
  intro x hx
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
  exact mem_sums.mpr ⟨S,hs.trans h,rfl⟩

omit [DecidableEq I] [Binary V] in
lemma sums_congr {w : I → V} (h : ∀ i ∈ A, v i = w i) : sums v A = sums w A := by
  exact image_congr fun S hs => sum_congr rfl fun i hi => h i (mem_powerset.mp hs hi)

omit [DecidableEq V] in
lemma sum_diff (v : I → V) (A B : Finset I) :
    (∑ i ∈ symmDiff A B, v i) = (∑ i ∈ A, v i) + (∑ i ∈ B, v i) := by
  have ha : (∑ i ∈ A \ B, v i) + (∑ i ∈ A ∩ B, v i) = ∑ i ∈ A, v i := by
    rw [← sum_union (disjoint_left.mpr (fun _ hi hj =>
      (mem_sdiff.mp hi).2 (mem_inter.mp hj).2))]
    congr 1; ext i; simp; tauto
  have hb : (∑ i ∈ B \ A, v i) + (∑ i ∈ A ∩ B, v i) = ∑ i ∈ B, v i := by
    rw [← sum_union (disjoint_left.mpr (fun _ hi hj =>
      (mem_sdiff.mp hi).2 (mem_inter.mp hj).1))]
    congr 1; ext i; simp; tauto
  rw [Finset.symmDiff_def,sum_union (disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1),← ha,← hb,add_add_add_comm,twice,add_zero]

lemma sums_add (hx : x ∈ sums v A) (hy : y ∈ sums v A) : x + y ∈ sums v A := by
  obtain ⟨S,hs,rfl⟩ := mem_sums.mp hx
  obtain ⟨R,hr,rfl⟩ := mem_sums.mp hy
  exact mem_sums.mpr ⟨_,symmDiff_subset_union.trans (union_subset hs hr),sum_diff v S R⟩

omit [DecidableEq I] [DecidableEq V] [Binary V] in
lemma Indep.mono (h : Indep v A) (hb : B ⊆ A) : Indep v B :=
  fun S hs => h S (hs.trans hb)

omit [DecidableEq V] in
lemma Indep.unique (h : Indep v A) {S R : Finset I} (hs : S ⊆ A) (hr : R ⊆ A)
    (he : (∑ i ∈ S, v i) = (∑ i ∈ R, v i)) : S = R :=
  symmDiff_eq_bot.mp (h _ (symmDiff_subset_union.trans (union_subset hs hr)) (by
    rw [sum_diff,he,twice]))

lemma Indep.card (h : Indep v A) : (sums v A).card = 2^A.card := by
  rw [sums,card_image_of_injOn,card_powerset]
  exact fun _ hs _ hr => h.unique (mem_powerset.mp hs) (mem_powerset.mp hr)

lemma Indep.outside (h : Indep v A) {i : I} (hi : i ∈ A) (hb : B ⊆ A)
    (hn : i ∉ B) : v i ∉ sums v B := by
  intro ht
  obtain ⟨S,hs,he⟩ := mem_sums.mp ht
  have eh : S = {i} := h.unique (hs.trans hb) (singleton_subset_iff.mpr hi)
    (by rwa [sum_singleton])
  exact hn (hs (by simp [eh]))

open Classical
variable [Fintype I] [Fintype V]

omit [Binary V] in
lemma zero_card {S : Finset I} (hs : S.Nonempty) :
    (univ.filter (fun v : I → V => (∑ i ∈ S, v i) = 0)).card * Fintype.card V ≤
      Fintype.card (I → V) := by
  obtain ⟨i,hi⟩ := hs
  let Z := univ.filter (fun v : I → V => (∑ i ∈ S, v i) = 0)
  let f : ↥Z × V → I → V := fun z => Function.update z.1.val i z.2
  have hin : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨w,hw⟩,y⟩ e
    change Function.update u i x = Function.update w i y at e
    have he : ∀ j, j ≠ i → u j = w j :=
      fun j hj => by simpa [Function.update_of_ne hj] using congrFun e j
    apply Prod.ext
    · apply Subtype.ext
      change u = w
      funext j
      by_cases hj : j = i
      · subst j
        have eqs : (∑ j ∈ S.erase i, u j) = (∑ j ∈ S.erase i, w j) :=
          sum_congr rfl fun j h => he j (mem_erase.mp h).1
        apply add_left_cancel (a := ∑ j ∈ S.erase i, u j)
        rw [sum_erase_add _ _ hi,eqs,sum_erase_add _ _ hi,
          (mem_filter.mp hu).2,(mem_filter.mp hw).2]
      exact he j hj
    · simpa using congrFun e i
  simpa only [Fintype.card_prod,Fintype.card_coe,Z] using Fintype.card_le_of_injective f hin

omit [Binary V] in
theorem dep_card (A : Finset I) :
    (univ.filter (fun v : I → V => ¬Indep v A)).card * Fintype.card V ≤
      2^A.card * Fintype.card (I → V) := by
  let U := A.powerset.erase ∅
  let bad := fun S : Finset I => univ.filter (fun v : I → V => (∑ i ∈ S, v i) = 0)
  have h : univ.filter (fun v : I → V => ¬Indep v A) ⊆ U.biUnion bad := by
    intro v hv
    have hn := (mem_filter.mp hv).2
    unfold Indep at hn
    push Not at hn
    obtain ⟨S,hs,hz,hne⟩ := hn
    exact mem_biUnion.mpr ⟨S,mem_erase.mpr ⟨hne.ne_empty,mem_powerset.mpr hs⟩,
      mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le))
  rw [sum_mul]
  refine (sum_le_sum (g := fun _ => Fintype.card (I → V)) fun S hs =>
    zero_card (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)).trans ?_
  rw [sum_const_nat (m := Fintype.card (I → V)) (by intros; rfl)]
  exact Nat.mul_le_mul_right _ (le_trans (card_le_card (erase_subset _ _)) (card_powerset _).le)

end Cube
