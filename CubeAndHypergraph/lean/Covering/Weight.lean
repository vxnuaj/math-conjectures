import Covering.Trace

/-! Lower bounds for the enumerator from the kernels of all coordinate
projections. These require only additive closure, not self-duality. -/
noncomputable section
open Finset
namespace Polar.Ternary
variable {d : ℕ}

def nullSet (L : Finset (V d)) (s : Finset (Fin d)) := L.filter (fun u => s ⊆ zeroes u)

theorem enumerator (L : Finset (V d)) :
    ∑ u ∈ L, 3^(zeroes u).card =
      ∑ s ∈ (univ : Finset (Fin d)).powerset, 2^s.card * (nullSet L s).card := by
  have h (u : V d) : 3^(zeroes u).card =
      ∑ s ∈ (univ : Finset (Fin d)).powerset, if s ⊆ zeroes u then 2^s.card else 0 := by
    rw [← sum_filter]
    have he : (univ : Finset (Fin d)).powerset.filter (fun s => s ⊆ zeroes u) = (zeroes u).powerset := by
      ext; simp
    rw [he]
    simpa using prod_one_add (f := fun _ => (2:ℕ)) (zeroes u)
  rw [sum_congr rfl (fun u _ => h u),sum_comm]
  refine sum_congr rfl (fun s _ => ?_)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

lemma null_bound {L : Finset (V d)} (hl : AdditiveSet L) (s : Finset (Fin d)) :
    L.card ≤ 4^s.card * (nullSet L s).card := by
  let f := fun (x : V d) (i : ↥s) => x i.val
  let D := (univ : Finset (↥s → Plane))
  have h (a : ↥s → Plane) : (L.filter fun x => f x = a).card ≤ (nullSet L s).card := by
    by_cases he : (L.filter fun x => f x = a).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      apply card_le_card_of_injOn (fun x => x+z) _ (fun _ _ _ _ h => add_right_cancel h)
      intro x hx
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hl.2 x hx z hz,fun i hi => ?_⟩
      have h1 : x i = z i := congrFun (ex.trans ez.symm) ⟨i,hi⟩
      exact mem_filter.mpr ⟨mem_univ _,by change x i + z i = 0; rw [h1]; exact congrFun (twice z) i⟩
    simp [not_nonempty_iff_eq_empty.mp he]
  have hm : Set.MapsTo f (L : Set (V d)) (D : Set (↥s → Plane)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm]
  apply (sum_le_sum fun a _ => h a).trans
  rw [sum_const,smul_eq_mul]
  unfold D
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,ZMod.card]

lemma summand {L : Finset (V d)} (hl : AdditiveSet L) (hc : L.card = 2^d)
    (s : Finset (Fin d)) :
    max (2^s.card) (2^(d-s.card)) ≤ 2^s.card * (nullSet L s).card := by
  apply max_le
  · have h : 0 ∈ nullSet L s := mem_filter.mpr ⟨hl.1,by simp [zeroes]⟩
    exact Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,h⟩)
  have h := null_bound hl s
  have hs : s.card ≤ d := by simpa using card_le_univ s
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^s.card by positivity)
  rw [← pow_add,Nat.add_sub_of_le hs,← hc,← mul_assoc,← mul_pow]
  exact h

theorem trace_lower {A : Finset (V d)} (ha : Flat A) :
    ∑ s ∈ (univ : Finset (Fin d)).powerset, max (2^s.card) (2^(d-s.card))
      ≤ 2^d * (trace A).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [ha.card]; positivity)
  rw [trace_formula ha hx,enumerator]
  exact sum_le_sum fun s _ => summand (ha.moved hx) ((move_size ..).trans ha.card) s

lemma weight0 (d) : ∑ s ∈ (univ : Finset (Fin d)).powerset, (2:ℝ)^s.card = 3^d := by
  have h := prod_one_add (f := fun _ => (2:ℝ)) (univ : Finset (Fin d))
  simpa [show (1:ℝ)+2 = 3 by norm_num] using h.symm

lemma weight1 (d) : ∑ s ∈ (univ : Finset (Fin d)).powerset, (2:ℝ)^(d-s.card) = 3^d := by
  have h := prod_add (fun _ => (1:ℝ)) (fun _ => 2) (univ : Finset (Fin d))
  have hc (s : Finset (Fin d)) : (univ \ s).card = d-s.card := by
    rw [card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]
  simpa only [prod_const,card_univ,Fintype.card_fin,hc,one_pow,one_mul,show (1:ℝ)+2 = 3 by norm_num]
    using h.symm

end Polar.Ternary
