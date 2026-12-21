import AssignmentEntropy
noncomputable section
open Finset
namespace Mass.Assignment
open Stable
variable {ι β : Type} [Fintype ι] {S : Finset β} {D : β → ι → ℕ}

theorem halfPlane (ne : S.Nonempty) (h : ∀ z : ι → ℂ, Stable.upper z →
    ∃ c : ℂ, ∀ x ∈ S, 0 < (c * powers (D x) z).im) : everyWeight S D := by
  intro w hw z hz bad
  obtain ⟨c,hc⟩ := h z hz
  have m : 0 < (c * form S D (fun x => (w x:ℂ)) z).im := by
    rw [form,mul_sum,Complex.im_sum]
    refine sum_pos (fun x hx => ?_) ne
    rw [mul_left_comm,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_pos (hw x hx) (hc x hx)
  rw [bad,mul_zero,Complex.zero_im] at m
  exact lt_irrefl _ m

theorem onePower {a : ι → ℕ} (ha : ∑ i, a i = 1) (z : ι → ℂ) :
    ∃ i, powers a z = z i := by
  classical
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have e := sum_erase_add univ a hi
  have h : ∑ j ∈ univ.erase i, a j = 0 := by omega
  refine ⟨i,?_⟩
  rw [powersSplit _ i,show a i = 1 by omega,pow_one,rest]
  rw [prod_eq_one (fun j hj => by rw [sum_eq_zero_iff.mp h j hj,pow_zero]),one_mul]

theorem linear (ne : S.Nonempty) (ht : total S D 1) : everyWeight S D := by
  apply halfPlane ne
  intro z hz
  refine ⟨1,fun x hx => ?_⟩
  obtain ⟨i,e⟩ := onePower (ht x hx) z
  rw [one_mul,e]
  exact hz i

theorem tiny (ne : S.Nonempty) (ht : total S D 0) : everyWeight S D := by
  apply halfPlane ne
  intro z _
  refine ⟨Complex.I,fun x hx => ?_⟩
  have e (i) : D x i = 0 := sum_eq_zero_iff.mp (ht x hx) i (mem_univ _)
  simp [powers,e]

theorem mirror {k : ℕ} (ht : total S D k) (hd : ∀ x ∈ S, ∀ i, D x i ≤ 1)
    (he : everyWeight S (fun x i => 1 - D x i)) : everyWeight S D := by
  intro w hw z hz
  let u := fun i => -(z i)⁻¹
  have hu : Stable.upper u := by
    intro i
    rw [show u i = -(z i)⁻¹ from rfl,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos (hz i) (Complex.normSq_pos.mpr (upperNe hz i))
  let c := (∏ i, z i) * (-1:ℂ)^(Fintype.card ι-k)
  have eq (x) (hx : x ∈ S) : powers (D x) z =
      c * powers (fun i => 1-D x i) u := by
    have t : ∑ i, (1 - D x i) = Fintype.card ι - k := by
      rw [sum_tsub_distrib _ (fun i _ => hd x hx i),ht x hx]
      simp
    unfold c powers
    rw [← t,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd x hx i) with e|e
    · simp [e,u,upperNe hz i]
    · simp [e]
  have cp : c ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => upperNe hz i)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have a := mul_ne_zero cp (he w hw _ hu)
  rw [form,mul_sum] at a
  rw [form,sum_congr rfl (fun x hx => by rw [eq x hx,mul_left_comm] :
    ∀ x ∈ S, (w x:ℂ)*powers (D x) z =
      c*((w x:ℂ)*powers (fun i => 1-D x i) u))]
  exact a

theorem three (h : Fintype.card ι = 3) (ne : S.Nonempty)
    {k : ℕ} (ht : total S D k) (hd : ∀ x ∈ S, ∀ i, D x i ≤ 1) : everyWeight S D := by
  obtain ⟨x,hx⟩ := ne
  have le : k ≤ 3 := by
    rw [← ht x hx]
    exact (sum_le_sum (fun i _ => hd x hx i)).trans (by simp [h])
  have c : total S (fun x i => 1-D x i) (3-k) := by
    intro y hy
    rw [sum_tsub_distrib _ (fun i _ => hd y hy i),ht y hy]
    simp [h]
  have a := mirror ht hd
  interval_cases k
  · exact tiny ⟨x,hx⟩ ht
  · exact linear ⟨x,hx⟩ ht
  · exact a (linear ⟨x,hx⟩ c)
  · exact a (tiny ⟨x,hx⟩ c)
end Mass.Assignment
