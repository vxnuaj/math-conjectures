import Heft.Partitions
import Mathlib.Data.Finset.Max

namespace Heft
open Finset

private noncomputable def cuts (s : ℝ) :=
  ((jumps.map Prod.fst).toFinset ×ˢ range 12).image
    fun p => (p.1:ℝ) + ((p.2:ℝ)-10)*s

private lemma cut {s : ℝ} {b : ℤ} (hb : b ∈ jumps.map Prod.fst) {t : ℕ} (ht : t < 12) :
    (b:ℝ) + ((t:ℝ)-10)*s ∈ cuts s :=
  mem_image.mpr ⟨(b,t),mem_product.mpr ⟨List.mem_toFinset.mpr hb,mem_range.mpr ht⟩,rfl⟩

private lemma at_cut {s a : ℝ} (hs : 5040 ≤ s) (ha : 0 ≤ a) (hu : a ≤ s)
    (he : a+s ≤ 50400) (hc : a ∈ cuts s) : s * lattice a s 10 ≤ (253915366005/2) := by
  obtain ⟨⟨b,t⟩,hb,rfl⟩ := mem_image.mp hc
  obtain ⟨hb,ht⟩ := mem_product.mp hb
  have ht : t < 12 := mem_range.mp ht
  have hb : b ∈ jumps.map Prod.fst := List.mem_toFinset.mp hb
  dsimp only at ha hu he ⊢
  have hb' : s ≤ max (b:ℝ) (50400-b) := by
    by_cases h : t < 10
    · have hlo : (t:ℝ) ≤ 9 := by exact_mod_cast (show t ≤ 9 by omega)
      apply le_max_of_le_left
      nlinarith
    · have hlo : (10:ℝ) ≤ t := by exact_mod_cast (show 10 ≤ t by omega)
      apply le_max_of_le_right
      nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ s)) (anchored b hb s hs hb')
  let f (j : ℕ) := W (b + ((j:ℝ)-10)*s)
  have sub : (range 10).image (fun j => t+j) ⊆ range 21 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  have hh := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun j _ _ => nonneg _)
  rw [sum_image (by intro i _ j _ h; exact Nat.add_left_cancel h)] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro j _
  unfold f
  congr 1
  push_cast
  ring

private lemma bound10 {s a : ℝ} (hs : 5040 ≤ s) (ha : 0 ≤ a) (hu : a ≤ s)
    (he : a+s ≤ 50400) : s * lattice a s 10 ≤ (253915366005/2) := by
  have zero : (0:ℝ) ∈ cuts s := by
    simpa using cut (s := s) (b:=0) (t:=10) (by decide +kernel) (by decide)
  have endpt : min s (50400-s) ∈ cuts s := by
    rcases le_total s (50400-s) with h|h
    · rw [min_eq_left h]
      convert (show ((0:ℤ):ℝ) + ((↑(11:ℕ):ℝ)-10)*s ∈ cuts s from cut (s:=s) (b:=0) (t:=11) (by decide +kernel) (by decide)) using 1
      norm_num
    · rw [min_eq_right h]
      convert cut (s:=s) (b:=50400) (t:=9) (by decide +kernel) (by decide) using 1
      norm_num
      ring
  let L := (cuts s).filter (· ≤ a)
  let R := (cuts s).filter (a ≤ ·)
  have zl : 0 ∈ L := mem_filter.mpr ⟨zero,ha⟩
  have er : min s (50400-s) ∈ R := mem_filter.mpr ⟨endpt,le_min hu (by linarith)⟩
  let l := L.max' ⟨_,zl⟩
  let r := R.min' ⟨_,er⟩
  have hl : l ∈ L := max'_mem _ _
  have hr : r ∈ R := min'_mem _ _
  obtain ⟨cl,la⟩ := mem_filter.mp hl
  obtain ⟨cr,ar⟩ := mem_filter.mp hr
  have h0 : 0 ≤ l := le_max' _ _ zl
  have h1 : r ≤ min s (50400-s) := min'_le _ _ er
  obtain ⟨h1,h2⟩ := le_min_iff.mp h1
  have bl := at_cut hs h0 (la.trans hu) (by linarith) cl
  have br := at_cut hs (ha.trans ar) h1 (by linarith) cr
  have clearAll (j) (hj : j ∈ range 10) : clear jumps (l+j*s) (r+j*s) := by
    intro z hz
    have hj' : j < 10 := mem_range.mp hj
    have hz' : (z.1:ℝ)-j*s ∈ cuts s := by
      have ht := cut (s:=s) (b:=z.1) (List.mem_map.mpr ⟨z,hz,rfl⟩) (show 10-j < 12 by omega)
      rw [Nat.cast_sub (by omega : j ≤ 10)] at ht
      convert ht using 1
      push_cast
      ring
    rcases le_total ((z.1:ℝ)-j*s) a with h|h
    · have hh : (z.1:ℝ)-j*s ≤ l := le_max' L _ (mem_filter.mpr ⟨hz',h⟩)
      exact Or.inr ⟨by linarith,by linarith⟩
    · have hh : r ≤ (z.1:ℝ)-j*s := min'_le R _ (mem_filter.mpr ⟨hz',h⟩)
      exact Or.inl ⟨by linarith,by linarith⟩
  obtain ⟨p,hp,hp',ep⟩ := between la ar
  have eq : lattice a s 10 = blend p (lattice l s 10) (lattice r s 10) := by
    unfold lattice blend
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [show a+j*s = blend p (l+j*s) (r+j*s) by unfold blend at *; linarith]
    exact affine hp hp' (clearAll j hj)
  rw [eq,blend]
  linarith only [mul_le_mul_of_nonneg_left bl (sub_nonneg.mpr hp'),mul_le_mul_of_nonneg_left br hp]

theorem large {s a : ℝ} (hs : 5040 ≤ s) (ha : 0 ≤ a) (hu : a ≤ s)
    (he : a+s ≤ 50400) (k : ℕ) : s * lattice a s k ≤ (253915366005/2) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ s)) (bound10 hs ha hu he)
  rcases le_total k 10 with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => nonneg _)
  · refine le_of_eq (sum_subset (range_mono h) ?_).symm
    intro j _ hj
    have hj' : (10:ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt (mt mem_range.mpr hj)
    apply right_zero
    nlinarith

theorem lattice_bound {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hu : a ≤ s)
    (he : a+s ≤ 50400) (k : ℕ) (hk : 50400 ≤ a+k*s) :
    s * lattice a s k ≤ (253915366005/2) := by
  rcases le_total s 5040 with h|h
  · exact small hu hs h k hk
  · exact large h ha hu he k
end Heft
