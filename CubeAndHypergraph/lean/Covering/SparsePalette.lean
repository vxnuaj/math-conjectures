import Covering.ComplementCut

/-! Uniform r-subsets. For each r-coloring at most (n/r)^r
choices are rainbow, including when some colors are unused. -/
open Finset Real Classical
noncomputable section
namespace Covers.Partite
open Law Lower

abbrev SubsetOf (n r : ℕ) := ↥((univ : Finset (Fin n)).powersetCard r)

variable {n r : ℕ} {ε : ℝ}

lemma card_subsets (n r : ℕ) : Fintype.card (SubsetOf n r) = n.choose r := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

lemma subset_size (e : SubsetOf n r) : e.val.card = r :=
  (mem_powersetCard.mp e.property).2

lemma has_subsets (h : r ≤ n) : Nonempty (SubsetOf n r) := by
  rw [← Fintype.card_pos_iff,card_subsets]
  exact Nat.choose_pos h

lemma fiber_estimate (x : Fin r → ℕ) (hx : ∑ i, x i = n) (hn : 0 < n) :
    (∏ i, (x i:ℝ)) * (r:ℝ)^r ≤ (n:ℝ)^r := by
  let z := fun i => (x i:ℝ) * r / n
  have he : ∑ i, (z i - 1) = 0 := by
    unfold z
    simp only [div_eq_mul_inv]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,← Nat.cast_sum,hx,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hu : ∏ i, z i ≤ ∏ i, exp (z i - 1) :=
    prod_le_prod (fun i _ => by unfold z; positivity)
      (fun i _ => by linarith [add_one_le_exp (z i - 1)])
  rw [← exp_sum,he,exp_zero] at hu
  unfold z at hu
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    div_le_iff₀ (by positivity),one_mul] at hu
  exact hu

lemma palette_count (f : Fin n → Fin r) (hn : 0 < n) :
    (count (fun a : SubsetOf n r => (a.val.val.map f).Nodup) : ℝ) * (r:ℝ)^r ≤ (n:ℝ)^r := by
  let Y := fun i => {x // f x = i}
  let T := (univ : Finset (SubsetOf n r)).filter fun a => (a.val.val.map f).Nodup
  have hall (a : T) (i : Fin r) : ∃ x : Y i, x.val ∈ a.val.val := by
    have hn' := (mem_filter.mp a.property).2
    have he : i ∈ a.val.val.val.map f := by
      rw [full hn' (by rw [Multiset.card_map,Fintype.card_fin];exact subset_size a.val)]
      exact mem_univ i
    obtain ⟨x,hx,hx'⟩ := Multiset.mem_map.mp he
    exact ⟨⟨x,hx'⟩,hx⟩
  choose g hg using hall
  have unique (a : T) (x : Fin n) (hx : x ∈ a.val.val) : (g a (f x)).val = x := by
    have e := (Multiset.nodup_map_iff_inj_on a.val.val.nodup).mp (mem_filter.mp a.property).2
    exact e _ (hg a (f x)) _ hx (g a _).property
  have hi : Function.Injective g := by
    intro a b e
    apply Subtype.ext
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [subset_size,subset_size])
    intro x hx
    rw [← unique a x hx,e]
    exact hg _ _
  have hu := Fintype.card_le_of_injective g hi
  rw [Fintype.card_pi,Fintype.card_coe] at hu
  have ht : ∑ i, Fintype.card (Y i) = n := by
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_fin]
  rw [count_eq]
  apply le_trans _ (fiber_estimate _ ht hn)
  exact mul_le_mul_of_nonneg_right (by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hu) (by positivity)

lemma in_set_count (S : Finset (Fin n)) (r : ℕ) :
    count (fun a : SubsetOf n r => a.val ⊆ S) ≤ S.card^r := by
  apply le_trans _ (Nat.choose_le_pow S.card r)
  rw [count_eq,← card_powersetCard]
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro a ha
  exact mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,subset_size _⟩

lemma choose_bound (hr : 0 < r) (hn : r ≤ n) (he : (r:ℝ)^2 ≤ ε*n) :
    (1-ε)*(n:ℝ)^r ≤ (r.factorial:ℝ)*n.choose r := by
  have hp : (0:ℝ) < n := by exact_mod_cast hr.trans_le hn
  have hs : (r:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1-ε ≤ 1+(r:ℝ)*(-(r:ℝ)/n) := by
    rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith
  have h2 : (-2:ℝ) ≤ -(r:ℝ)/n := by rw [le_div_iff₀ hp]; linarith
  have h3 := mul_le_mul_of_nonneg_right (h.trans (one_add_mul_le_pow h2 r))
    (pow_nonneg hp.le r)
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hp.ne',← sub_eq_add_neg] at h3
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial n r)
  rw [Nat.cast_pow,Nat.cast_sub (by omega : r ≤ n+1),Nat.cast_add,Nat.cast_one,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at ht
  exact h3.trans ((pow_le_pow_left₀ (by linarith) (by linarith : (n:ℝ) - r ≤ n+1-r) r).trans ht)

variable [Nonempty (SubsetOf n r)]

lemma palette_prob (hr : 2 ≤ r) (hn : r ≤ n) (he : (r:ℝ)^2 ≤ ε*n) (hs : ε ≤ 1/2)
    (f : Fin n → Fin r) :
    (flat (SubsetOf n r)).avg (fun a => flag (a.val.val.map f).Nodup) ≤ chance r + ε := by
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : 0 < n := by omega
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans he) (by positivity)
  rw [flat_flag,card_subsets,div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn))]
  apply le_of_mul_le_mul_left _ hf
  calc
    _ ≤ chance r * (n:ℝ)^r := by
      rw [chance,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (palette_count f hm) hf.le
    _ ≤ (chance r + ε) * ((1-ε)*(n:ℝ)^r) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ 1-(chance r+ε) by linarith [chance_half hr]) hε]
    _ ≤ _ := by
      rw [mul_left_comm (r.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_left (choose_bound (by omega) hn he)
        (add_nonneg (chance_pos (by omega)).le hε)

def scale (r : ℕ) : ℝ := 2*r.factorial*(2*(r:ℝ))^r

lemma inside_prob (hr : 0 < r) (hn : r ≤ n) (he : (r:ℝ)^2 ≤ ε*n) (hs : ε ≤ 1/2)
    (S : Finset (Fin n)) (hS : S.card = 2*r) :
    (flat (SubsetOf n r)).avg (fun a => flag (a.val ⊆ S)) ≤ scale r / (n:ℝ)^r := by
  have hm : 0 < n := by omega
  rw [flat_flag,card_subsets,div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn)) (by positivity)]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (in_set_count S r)
  rw [Nat.cast_pow,hS,Nat.cast_mul,Nat.cast_ofNat] at h
  have h' : (n:ℝ)^r ≤ 2*((r.factorial:ℝ)*n.choose r) := by
    nlinarith [choose_bound hr hn he,mul_le_mul_of_nonneg_right hs (pow_nonneg (by positivity : (0:ℝ) ≤ n) r)]
  apply (mul_le_mul h h' (by positivity) (by positivity)).trans
  unfold scale
  exact le_of_eq (by ring)

end Covers.Partite
