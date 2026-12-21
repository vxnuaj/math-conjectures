import Covering.Capped
import Covering.Blocks

/-!
A capped multiplicity comparison for arbitrary (possibly improper) colorings.
A row either has enough images marked with certainty or has large expected
truncated score. The factors and their edge sets need not be identical.
-/
open Finset
namespace Covers.Product
noncomputable section
open Classical Blocks
variable {I W C X : Type} [Fintype I] [DecidableEq I] [DecidableEq W]
  [DecidableEq C] [DecidableEq X] {E : I → Type}
  [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

def lab (A : ∀ i, E i → Finset W) (f : I × W → C) (e : ∀ i, E i) : Multiset C :=
  ∑ i, (A i (e i)).val.map fun w => f (i,w)

/-- Universal bound over edge-injective colorings of the tagged product. -/
def floorScore (A : ∀ i, E i → Finset W) (z L : ℝ) : Prop :=
  ∀ (K : Type) [DecidableEq K] (f : I × W → K),
    (∀ e, (lab A f e).Nodup) → L ≤ Cap.score z (lab A f)

variable (A : ∀ i, E i → Finset W) (f : I × W → C)

def localLabel (i : I) (x : E i) := (A i x).val.map fun w => f (i,w)

def repair (S : Finset I) (x : I × W) : (I × W) ⊕ C :=
  if x.1 ∈ S then Sum.inl x else Sum.inr (f x)

omit [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [DecidableEq W] [DecidableEq C] in
lemma repair_eq (S : Finset I) (e : ∀ i, E i) :
    lab A (repair f S) e =
    (part (localLabel A id) S e).map Sum.inl +
      (part (localLabel A f) (univ \ S) e).map Sum.inr := by
  unfold lab part
  conv_lhs => rw [← union_sdiff_of_subset (subset_univ S), sum_union disjoint_sdiff_self_right]
  congr 1
  · symm
    change Multiset.mapAddMonoidHom Sum.inl _ = _
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    change ((A i (e i)).val.map (fun w => (i,w))).map Sum.inl = _
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp [repair,hi]
  · symm
    change Multiset.mapAddMonoidHom Sum.inr _ = _
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    change ((A i (e i)).val.map (fun w => f (i,w))).map Sum.inr = _
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp [repair,(mem_sdiff.mp hi).2]

omit [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [DecidableEq W] [Fintype I] in
lemma simple (S : Finset I) (e : ∀ i, E i) : (part (localLabel A id) S e).Nodup := by
  induction S using Finset.induction_on with
  | empty => simp [part]
  | @insert i S hi ih =>
    have eq : part (localLabel A id) (insert i S) e =
        localLabel A id i (e i) + part (localLabel A id) S e := sum_insert hi
    rw [eq, Multiset.nodup_add]
    refine ⟨Multiset.Nodup.map (fun _ _ h => congrArg Prod.snd h) (A i (e i)).nodup, ih, ?_⟩
    apply Multiset.disjoint_left.mpr
    intro z hz h
    obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨j,hj,hj'⟩ := Multiset.mem_sum.mp h
    obtain ⟨u,_,hu⟩ := Multiset.mem_map.mp hj'
    exact hi ((show j = i from congrArg Prod.fst hu) ▸ hj)

omit [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [DecidableEq W] [DecidableEq C] in
lemma repair_simple (S : Finset I) (e : ∀ i, E i)
    (h : (part (localLabel A f) (univ \ S) e).Nodup) :
    (lab A (repair f S) e).Nodup := by
  rw [repair_eq, Multiset.nodup_add]
  refine ⟨Multiset.Nodup.map Sum.inl_injective (simple A S e),
    Multiset.Nodup.map Sum.inr_injective h, Multiset.disjoint_left.mpr ?_⟩
  intro z hz h'
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨y,_,he⟩ := Multiset.mem_map.mp h'
  cases he

omit [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [DecidableEq W] [DecidableEq C] in
lemma recover (S : Finset I) (w e g : ∀ i, E i)
    (h1 : sub S e = sub S g)
    (h2 : lab A f (patch S w e) = lab A f (patch S w g)) :
    lab A (repair f S) e = lab A (repair f S) g := by
  change part (localLabel A f) univ _ = part (localLabel A f) univ _ at h2
  rw [split_patch,split_patch] at h2
  rw [repair_eq,repair_eq,part_eq _ S e g h1,add_left_cancel h2]

def base (b : ℕ) := b ^ (4*b^2)

def chance (b : ℕ) (p : ℝ) (x : Multiset C) : ℝ :=
  min (p * weight (base b) x) 1

lemma chance_mem {p : ℝ} (b : ℕ) (hp : 0 ≤ p) (x : Multiset C) :
    chance b p x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (mul_nonneg hp (Nat.cast_nonneg _)) zero_le_one, min_le_right _ _⟩

omit [DecidableEq W] in
theorem protect {b t : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (ht : (2*b^2)*t ≤ Fintype.card (∀ i, E i))
    {z p L : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hl : floorScore A z L)
    (F : (∀ i, E i) → X) (v : X → Multiset C) (hv : ∀ i, v (F i) = lab A f i)
    :
    t ≤ (univ.filter fun i => chance b p (v (F i)) = 1).card ∨
    p * L ≤ ∑ x ∈ univ.image F, Cap.term z F x * chance b p (v x) := by
  let R := localLabel A f
  obtain ⟨S,s,g,_,hS,hproper,hg,hm,havg⟩ := delete R univ hb bound
  let U : Finset (∀ i, E i) := univ.filter fun i => s ≤ (2*b^2)*g i
  have hU : Fintype.card (∀ i, E i) ≤ 2*b^2 * U.card := many g hb hg havg
  have pos : 0 < (2*b^2) := Nat.mul_pos (by decide) (Nat.pow_pos hb)
  have hweight (w) (hw : w ∈ U) (e) :
      b^S.card ≤ weight (base b) (v (F (patch S w e))) := by
    rw [hv]
    exact block_weight R S w e hb hS
      ((mem_filter.mp hw).2.trans (Nat.mul_le_mul_left _ (hm w)))
  let k := b ^ S.card
  rcases le_total 1 (p * (k:ℝ)) with hlarge|hsmall
  · left
    apply (Nat.le_of_mul_le_mul_left (ht.trans hU) pos).trans
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,min_eq_right (hlarge.trans ?_)⟩
    have eq : patch S i i = i := funext fun j => by simp [patch]
    have h := hweight i hi i
    rw [eq] at h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp
  right
  have ne : 0 < Fintype.card (∀ i, E i) := Fintype.card_pos
  have u : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (ne.trans_le hU))
  obtain ⟨w,hw⟩ := u
  let T := univ.image (fun e => F (patch S w e))
  have st : T ⊆ univ.image F := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ _)
  have pay (x) (hx : x ∈ T) : p * k ≤ chance b p (v x) := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact le_min (mul_le_mul_of_nonneg_left (by exact_mod_cast hweight w hw e) hp) hsmall
  have a := hl _ (repair f S) (fun e => repair_simple A f S e (hproper e))
  have h := Cap.restrict_le hz (lab A (repair f S)) F (patch S w) (sub S)
    (separate S w) (fun i j h₁ h₂ => recover A f S w i j h₁
      (by rw [← hv,← hv,h₂])) T (fun i => mem_image_of_mem _ (mem_univ i))
  have key : L ≤ (k : ℝ) * ∑ x ∈ T, Cap.term z F x :=
    (a.trans h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_part S bound)
      (sum_nonneg fun i _ => (Cap.term_mem hz F i).1))
  apply (mul_le_mul_of_nonneg_left key hp).trans
  rw [← mul_assoc, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg st
    (fun i _ _ => mul_nonneg (Cap.term_mem hz F i).1 (chance_mem b hp _).1))
  refine sum_le_sum fun x hx => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pay x hx) (Cap.term_mem hz F x).1
