import Covering.Frames
import Covering.CellDensity

/-! Shifted bottom-size intervals. Nonnegative right endpoints include
the first truncated interval automatically. -/
open Finset Classical
noncomputable section
namespace Cube

variable {I : Type} [Fintype I] [DecidableEq I] {q d l t L k : ℕ} [NeZero q]
    {D : Finset I} {x : I → Fin q} {p : ℝ}

def band (I : Type) [Fintype I] [DecidableEq I] (q d l L k : ℕ) [NeZero q] :=
  (layer I q l).filter fun P => k < (bottom P).card + L ∧ (live P).card ≤ k+d

def endpoints (I : Type) [Fintype I] (L : ℕ) := range (Fintype.card I + L)

lemma band_sub (hk : (base D x).card ≤ k) (hk' : k < (base D x).card + L) :
    row D x l ⊆ band I q D.card l L k := by
  intro P hp
  obtain ⟨ha,hb⟩ := base_bounds hp
  exact mem_filter.mpr ⟨row_layer _ _ _ hp,by omega,by omega⟩

lemma sum_band (I : Type) [Fintype I] [DecidableEq I] (q d l L : ℕ) [NeZero q] :
    ∑ k ∈ endpoints I L, (band I q d l L k).card ≤ (layer I q l).card * (L+d) := by
  unfold band
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans _ (sum_const_nat (s := layer I q l) (f := fun _ => L+d) (by intros; rfl)).le
  apply sum_le_sum; intro P _
  rw [← card_filter]
  let a := (bottom P).card
  apply le_trans _ (show (Ico (a-d) (a+L)).card ≤ L+d by rw [Nat.card_Ico]; omega)
  apply card_le_card
  intro k hk
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
  have hc := bottom_card P
  rw [mem_Ico]; unfold a; omega

omit [DecidableEq I] in
lemma endpoint {s i : ℕ} (h : s ≤ Fintype.card I) (hi : i < L) :
    ∃ k ∈ endpoints I L, k%L = i ∧ s ≤ k ∧ k < s+L := by
  have hm := Nat.mod_lt s (show 0 < L by omega)
  have he := Nat.mod_add_div s L
  by_cases hh : s%L ≤ i
  · refine ⟨i+L*(s/L),mem_range.mpr (by omega),?_,by omega,by omega⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  refine ⟨i+L*(s/L+1),mem_range.mpr ?_,?_,?_,?_⟩
  all_goals first | rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] | rw [mul_add,mul_one]; omega

theorem shift (hL : 0 < L) (hp : 0 ≤ p)
    (hh : ∀ k, ∃ S : Finset (Cell I q), S ⊆ band I q d l L k ∧
      (S.card:ℝ) ≤ p * (band I q d l L k).card ∧
      ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, (base D x).card ≤ k →
        k < (base D x).card + L → t ≤ (S ∩ row D x l).card) :
    affordable I q d l t ((1 + (d:ℝ)/L)*p) := by
  choose S hs hc he using hh
  let E := endpoints I L
  let F := fun i => E.filter (fun k => k%L = i)
  let c := (1 + (d:ℝ)/L)*p*(layer I q l).card
  have hb : (∑ i ∈ range L, ∑ k ∈ F i, ((S k).card:ℝ)) ≤ ∑ _ ∈ range L, c := by
    have hx : ∀ k ∈ E, k%L ∈ range L := fun k _ => mem_range.mpr (Nat.mod_lt k hL)
    rw [sum_fiberwise_of_maps_to hx,sum_const,nsmul_eq_mul,card_range]
    apply (sum_le_sum fun k _ => hc k).trans
    rw [← mul_sum,← Nat.cast_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_band ..)) hp)
    have hpos : (0:ℝ) < L := Nat.cast_pos.mpr hL
    push_cast; unfold c; field_simp; exact le_rfl
  obtain ⟨i,hi,hi'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hL.ne') hb
  refine ⟨(F i).biUnion S,?_,?_,?_⟩
  · intro P hp'
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp'
    exact (mem_filter.mp (hs k hk)).1
  · intro D hd x
    obtain ⟨k,hk,hm,h1,h2⟩ := endpoint (card_le_univ (base D x)) (mem_range.mp hi)
    exact (he k D hd x h1 h2).trans (card_le_card fun P hp' =>
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,hm⟩,(mem_inter.mp hp').1⟩,
        (mem_inter.mp hp').2⟩)
  apply le_trans _ hi'
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

end Cube
