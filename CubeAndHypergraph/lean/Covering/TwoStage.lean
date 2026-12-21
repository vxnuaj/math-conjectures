import Covering.TwoSamples

/-! Average the cost of the central sample only over blocks whose
central interval contains the given candidate. -/
open Finset Real Classical
noncomputable section
namespace Cube.Focus
variable {q d l t h h' b c L e z : ℕ} [NeZero q] {p p' Q Q' : ℝ}

lemma core_sum (I : Type) [Fintype I] [DecidableEq I] (q d l L b c : ℕ) [NeZero q] :
    ∑ k ∈ endpoints I L, (core I q d l L k b c).card ≤ (layer I q l).card * (L+(c-b)) := by
  unfold core band
  simp_rw [filter_filter,card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s := layer I q l) (f := fun _ => L+(c-b)) (by intros; rfl)).le
  apply sum_le_sum
  intro P _
  rw [← card_filter]
  let a := (bottom P).card
  apply le_trans _ (show (Ico (a-c) (a+L-b)).card ≤ L+(c-b) by rw [Nat.card_Ico]; omega)
  apply card_le_card
  intro k hk
  obtain ⟨_,_,h1,h2⟩ := mem_filter.mp hk
  rw [mem_Ico]
  unfold a
  omega

def cost (d L b c z e : ℕ) (p p' : ℝ) :=
  (1 + ((c-b:ℕ):ℝ)/L)*p + (1+(d:ℝ)/L)*extra p' z e

theorem two_stage (I : Type) [Fintype I] [DecidableEq I]
    (he : enough q d l t h h' b c L z e p p' Q Q') (hL : 0 < L) :
    affordable I q d l t (cost d L b c z e p p') := by
  choose S hs hc ht using block I he
  let E := endpoints I L
  let F := fun i => E.filter (fun k => k%L = i)
  let y := cost d L b c z e p p' * (layer I q l).card
  have hcost : (∑ i ∈ range L, ∑ k ∈ F i, ((S k).card:ℝ)) ≤ ∑ _ ∈ range L, y := by
    have hx : ∀ k ∈ E, k%L ∈ range L := fun k _ => mem_range.mpr (Nat.mod_lt k hL)
    rw [sum_fiberwise_of_maps_to hx,sum_const,nsmul_eq_mul,card_range]
    apply (sum_le_sum fun k _ => hc k).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    have p0 := he.2.2.1.pos
    have p1 := he.2.2.2.1.pos
    have pos : 0 ≤ extra p' z e := by unfold extra; positivity
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (core_sum ..)) p0.le)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_band ..)) pos))
    have hpos : (0:ℝ) < L := Nat.cast_pos.mpr hL
    push_cast
    unfold y cost
    field_simp
    exact le_of_eq (by ring)
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hL.ne') hcost
  refine ⟨(F i).biUnion S,?_,?_,?_⟩
  · intro P hp'
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp'
    exact (mem_filter.mp (hs k hk)).1
  · intro D hd x
    obtain ⟨k,hk,hm,h1,h2⟩ := endpoint (card_le_univ (base D x)) (mem_range.mp hi)
    exact (ht k D hd x h1 h2).trans (card_le_card fun P hp' =>
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,hm⟩,(mem_inter.mp hp').1⟩,
        (mem_inter.mp hp').2⟩)
  apply le_trans _ hi'
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

end Cube.Focus
