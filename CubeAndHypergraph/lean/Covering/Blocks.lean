import Covering.Collision

/-!
Delete one or two factors witnessing a color collision. The bookkeeping
retains both one forced tuple and an averaged lower bound on the number
of collisions, without a concentration assumption on the product edge.
-/
open Finset
namespace Covers.Blocks
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

omit [∀ i, Nonempty (E i)] [Fintype I] in
lemma card_part (D : Finset I) {b : ℕ} (bound : ∀ i, Fintype.card (E i) ≤ b) :
    Fintype.card ((i : D) → E i) ≤ b ^ D.card := by
  rw [Fintype.card_pi]
  apply le_trans (prod_le_prod' (fun (i : D) _ => bound i))
  rw [prod_const, card_univ, Fintype.card_coe]

def patch (D : Finset I) (w e : ∀ i, E i) (i : I) := if i ∈ D then w i else e i

def sub (D : Finset I) (e : ∀ i, E i) (i : D) := e i

omit [∀ i, Nonempty (E i)] [∀ i, Fintype (E i)] [Fintype I] in
lemma separate (D : Finset I) (w e f : ∀ i, E i)
    (h : sub D e = sub D f) (hg : patch D w e = patch D w f) : e = f := by
  funext i
  by_cases hi : i ∈ D
  · exact congrFun h ⟨i,hi⟩
  · simpa [patch,hi] using congrFun hg i

omit [∀ i, Nonempty (E i)] in
lemma count_patch (D : Finset I) {b : ℕ} (bound : ∀ i, Fintype.card (E i) ≤ b)
    (w : ∀ i, E i) :
    Fintype.card (∀ i, E i) ≤ b ^ D.card * (univ.filter fun e => sub D e = sub D w).card := by
  let T := univ.filter fun e => sub D e = sub D w
  have ok (e) : patch D w e ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,funext fun i => ?_⟩
    simp [sub, patch, i.property]
  let u : (∀ i, E i) → ((i : D) → E i) × T := fun e =>
    (sub D e, ⟨patch D w e,ok e⟩)
  have inj : Function.Injective u := fun e f h =>
    separate D w e f (congrArg Prod.fst h) (congrArg (fun x => x.2.val) h)
  have h := Fintype.card_le_of_injective u inj
  rw [Fintype.card_prod, Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_part D bound))

variable (A : ∀ i, E i → Multiset C)

def part (D : Finset I) (e : ∀ i, E i) := ∑ i ∈ D, A i (e i)

omit [∀ i, Nonempty (E i)] [∀ i, Fintype (E i)] [Fintype I] [DecidableEq I] [DecidableEq C] in
lemma part_eq (D : Finset I) (e f : ∀ i, E i) (h : sub D e = sub D f) :
    part A D e = part A D f := by
  apply sum_congr rfl
  intro i hi
  exact congrArg (A i) (congrFun h ⟨i,hi⟩)

lemma defect_add (a b : Multiset C) : defect a + defect b ≤ defect (a+b) := by
  have h := card_union_le a.toFinset b.toFinset
  have := a.toFinset_card_le
  have := b.toFinset_card_le
  unfold defect
  rw [Multiset.card_add, Multiset.toFinset_add]
  omega

lemma defect_pos (a : Multiset C) (h : ¬a.Nodup) : 0 < defect a := by
  have eq := Multiset.toFinset_card_eq_card_iff_nodup (m := a)
  have hn : a.toFinset.card ≠ a.card := fun h1 => h (eq.mp h1)
  have := a.toFinset_card_le
  unfold defect
  omega

omit [∀ i, Nonempty (E i)] [∀ i, Fintype (E i)] [Fintype I] in
lemma witness (D : Finset I) (w : ∀ i, E i) (h : ¬(part A D w).Nodup) :
    ∃ S ⊆ D, S.Nonempty ∧ S.card ≤ 2 ∧ 0 < defect (part A S w) := by
  induction D using Finset.induction_on with
  | empty => simp [part] at h
  | @insert i D hi ih =>
    have eq : part A (insert i D) w = A i (w i) + part A D w :=
      sum_insert hi
    rw [eq, Multiset.nodup_add] at h
    by_cases h1 : (A i (w i)).Nodup
    · by_cases h2 : (part A D w).Nodup
      · have h3 : ¬Disjoint (A i (w i)) (part A D w) :=
          fun hc => h ⟨h1,h2,hc⟩
        rw [Multiset.disjoint_left] at h3
        push Not at h3
        obtain ⟨x,hx,hy⟩ := h3
        obtain ⟨j,hj,hj'⟩ := Multiset.mem_sum.mp hy
        have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
        refine ⟨{i,j},insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.mpr (mem_insert_of_mem hj)),insert_nonempty _ _,
          by simp [ne],defect_pos _ ?_⟩
        simp only [part,sum_pair ne,Multiset.nodup_add]
        exact fun hh => Multiset.disjoint_left.mp hh.2.2 hx hj'
      obtain ⟨S,hS,hS'⟩ := ih h2
      exact ⟨S,hS.trans (subset_insert _ _),hS'⟩
    exact ⟨{i},singleton_subset_iff.mpr (mem_insert_self _ _),singleton_nonempty _,
      by simp,by simpa [part] using defect_pos _ h1⟩

/- The total number of deleted factors is at most twice the number of
disjoint witnesses. The function g counts witnesses realized on each edge.
Each depends on at most two factors, so its total mass is at least N/b². -/
omit [∀ i, Nonempty (E i)] in
theorem delete (D : Finset I) {b : ℕ} (hb : 1 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b) :
    ∃ (S : Finset I) (s : ℕ) (g : (∀ i, E i) → ℕ),
      S ⊆ D ∧ S.card ≤ 2*s ∧
      (∀ e, (part A (D \ S) e).Nodup) ∧
      (∀ e, g e ≤ s) ∧ (∀ e, g e ≤ defect (part A S e)) ∧
      Fintype.card (∀ i, E i) * s ≤ b^2 * ∑ e, g e := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases H : ∀ e, (part A D e).Nodup
    · exact ⟨∅,0,fun _ => 0,by simp [H]⟩
    push Not at H
    obtain ⟨w,hw⟩ := H
    obtain ⟨B,hB,ne,sz,hcol⟩ := witness A D w hw
    have lt : D \ B ⊂ D := by
      obtain ⟨x,hx⟩ := ne
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hB hx))).2 hx⟩
    obtain ⟨S,s,g,hS,hcard,hn,hg,hl,hmean⟩ := ih (D \ B) lt
    have dis : Disjoint B S := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hS hj)).2 hi
    let ind (e : ∀ i, E i) := if sub B e = sub B w then 1 else (0:ℕ)
    refine ⟨B ∪ S,s+1,fun e => ind e + g e,union_subset hB (hS.trans sdiff_subset),?_,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis]
      omega
    · rw [sdiff_sdiff_left] at hn; exact hn
    · intro e
      have := hg e
      simp only [ind]
      split <;> omega
    · intro e
      have eq : part A (B ∪ S) e = part A B e + part A S e := sum_union dis
      rw [eq]
      apply le_trans _ (defect_add _ _)
      refine Nat.add_le_add ?_ (hl e)
      simp only [ind]
      split
      next he => rw [part_eq A B e w he]; exact hcol
      exact Nat.zero_le _
    · have c : Fintype.card (∀ i, E i) ≤ b^2 * ∑ e, ind e := by
        unfold ind
        rw [← sum_filter,sum_const_nat (m := 1) (by intros; rfl),mul_one]
        exact (count_patch B bound w).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb sz))
      rw [sum_add_distrib,mul_add,mul_add,mul_one,add_comm]
      exact Nat.add_le_add c hmean

/-- A deterministic first-moment estimate. -/
theorem many {J : Type} [Fintype J] (g : J → ℕ) {s b : ℕ}
    (hb : 1 ≤ b) (hg : ∀ e, g e ≤ s)
    (hm : Fintype.card J * s ≤ b^2 * ∑ e, g e) :
    Fintype.card J ≤ (2*b^2) * (univ.filter fun e => s ≤ (2*b^2)*g e).card := by
  by_cases hs : s = 0
  · simp only [hs,Nat.zero_le,filter_true,card_univ]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos hb))
  let k := 2*b^2
  let D := univ.filter fun e => s ≤ k*g e
  have key (e) : k*g e ≤ s + if e ∈ D then k*s else 0 := by
    by_cases he : e ∈ D
    · rw [if_pos he]
      exact (Nat.mul_le_mul_left k (hg e)).trans (Nat.le_add_left _ _)
    · rw [if_neg he]
      have h : ¬s ≤ k*g e := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
  have bound := sum_le_sum (s := univ) (fun e _ => key e)
  rw [← mul_sum, sum_add_distrib, sum_const_nat (f := fun _ => s) (m := s) (by intros; rfl),card_univ,
      sum_ite_mem,univ_inter,sum_const_nat (f := fun _ => k*s) (m := k*s) (by intros; rfl)] at bound
  have hh : 2*(Fintype.card J*s) ≤ k * ∑ e, g e := by
    unfold k
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hs)
  change Fintype.card J * s ≤ k * D.card * s
  rw [mul_comm k D.card, mul_assoc]
  omega

omit [∀ i, Nonempty (E i)] [∀ i, Fintype (E i)] [DecidableEq C] in
lemma split_patch (D : Finset I) (w e : ∀ i, E i) :
    part A univ (patch D w e) = part A D w + part A (univ \ D) e := by
  unfold part
  conv_lhs => rw [← union_sdiff_of_subset (subset_univ D), sum_union disjoint_sdiff_self_right]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [patch,hi]
  · exact sum_congr rfl fun i hi => by simp [patch,(mem_sdiff.mp hi).2]

omit [∀ i, Nonempty (E i)] [∀ i, Fintype (E i)] in
lemma block_weight (D : Finset I) (w e : ∀ i, E i)
    {b s : ℕ} (hb : 1 ≤ b) (hD : D.card ≤ 2*s)
    (hw : s ≤ (2*b^2)*defect (part A D w)) :
    b ^ D.card ≤ weight (b^(4*b^2)) (part A univ (patch D w e)) := by
  rw [split_patch]
  unfold weight
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hb
  have le := defect_add (part A D w) (part A (univ \ D) e)
  have he := Nat.mul_le_mul_left (2*b^2) ((Nat.le_add_right _ _).trans le)
  have ar := Nat.mul_le_mul_left 2 (hw.trans he)
  rw [← mul_assoc, ← mul_assoc] at ar
  exact hD.trans ar
