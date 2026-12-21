import Covering.RareBlock
import Covering.IdleShift

/-! Average over shifts separately for the two levels and for the
repair set, which may occupy the entire block. -/
open Finset Classical
noncomputable section
namespace Cube.Rare

variable {I : Type} [DecidableEq I] [Fintype I]
    {q d a b l L e z t : ℕ} [NeZero q] {g : Bool} {M M' u p p' : ℝ}

lemma sum_band (I : Type) [Fintype I] [DecidableEq I] (q a b l L : ℕ) [NeZero q] :
    ∑ k ∈ endpoints I L, (band I q l a b L k).card ≤ (layer I q l).card * (L+b) := by
  unfold band
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s := layer I q l) (f := fun _ => L+b) (by intros; rfl)).le
  apply sum_le_sum; intro P _
  rw [← card_filter]
  let c := (bottom (plain a P)).card
  apply le_trans _ (show (Ico (c-b) (c+L)).card ≤ L+b by rw [Nat.card_Ico]; omega)
  apply card_le_card
  intro k hk
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
  rw [mem_Ico]; unfold c; omega

lemma sum_paid (I : Type) [Fintype I] [DecidableEq I] (q a b l : ℕ) [NeZero q]
    (hL : 0 < L) (hp : 0 ≤ p) :
    ∑ k ∈ endpoints I L, p*(band I q l a b L k).card ≤
      L*((1+(b:ℝ)/L)*p*(layer I q l).card) := by
  rw [← mul_sum,← Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_band ..)) hp).trans
  push_cast
  exact le_of_eq (by field_simp)

def price (L d b z e : ℕ) (p p' : ℝ) :=
  (1+(b:ℝ)/L)*p + (1+((b+2:ℕ):ℝ)/L)*(p'/2^z) + (1+(d:ℝ)/L)*(3/2^e)

theorem assemble (hL : 0 < L) (ha : a < q) (ha' : 2 ≤ a) (hb : g = true → b=0)
    (ht : 0 < t) (hc : supply I q d a b l t g M M')
    (hp : funded q d L (shortDim b l z) e t M u p)
    (hp' : funded q d L (shortDim b l z + (d+e)) e t M' u p') :
    Idle.affords I q d l t g (price L d b z e p p') := by
  choose S hs hc' he using fun k => block k ha ha' hb ht hc hp hp'
  let E := endpoints I L
  let F := fun i => E.filter (fun k => k%L = i)
  let c := price L d b z e p p'*(layer I q l).card
  have hb : (∑ i ∈ range L, ∑ k ∈ F i, ((S k).card:ℝ)) ≤ ∑ _ ∈ range L, c := by
    have hx : ∀ k ∈ E, k%L ∈ range L := fun k _ => mem_range.mpr (Nat.mod_lt k hL)
    rw [sum_fiberwise_of_maps_to hx,sum_const,nsmul_eq_mul,card_range]
    apply (sum_le_sum fun k _ => hc' k).trans
    have hh := hp'.1
    rw [sum_add_distrib,sum_add_distrib]
    apply (add_le_add (add_le_add (sum_paid I q a b l hL hp.1)
      (sum_paid I q a (b+2) l hL (by positivity : 0 ≤ p'/2^z)))
      (sum_paid I q a d l hL (by positivity : 0 ≤ 3/(2:ℝ)^e))).trans
    unfold c price
    exact le_of_eq (by ring)
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hL.ne') hb
  refine ⟨(F i).biUnion S,?_,?_,?_⟩
  · intro P hh
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hh
    exact (mem_filter.mp (hs k hk)).1
  · intro D hd x
    obtain ⟨k,hk,hm,h1,h2⟩ := endpoint (card_le_univ (fixedSet a D x)) (mem_range.mp hi)
    exact (he k D hd x h1 h2).trans (card_le_card fun P hp' =>
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,hm⟩,(mem_inter.mp hp').1⟩,
        (mem_inter.mp hp').2⟩)
  apply le_trans _ hi'
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

end Cube.Rare
