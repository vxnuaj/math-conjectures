import Covering.Rounding

/-! A bound on the mass removed by the cutoff at one quarter of the
number of free nonstar positions. It is uniform in the alphabet. -/
open Finset Real Classical Covers.Law
noncomputable section
namespace Cube

variable {q d l m j b : ℕ}

lemma size_all (q : ℕ) (hl : l ≤ d) (j : ℕ) :
    size q d l j = d.choose l * (d-l).choose j * (q-1)^j := by
  by_cases h : j ≤ d-l
  · exact size_eq hl h
  rw [size,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  by_cases hj : d < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  simp [Nat.choose_eq_zero_of_lt (by omega : d-j < l)]

lemma tail_factor (q b : ℕ) (hl : l ≤ d) :
    tail q d l b = d.choose l * tail q (d-l) 0 b := by
  unfold tail
  rw [mul_sum]
  symm
  apply Eq.trans (b := ∑ j ∈ range (d+1),
    d.choose l * (if b ≤ j then size q (d-l) 0 j else 0))
  · apply sum_subset (range_mono (by omega))
    intro j _ hj
    have h : d-l < j := by rw [mem_range] at hj; omega
    simp [size,Nat.choose_eq_zero_of_lt h]
  exact sum_congr rfl fun j _ => by
    rw [size_all q hl]
    simp [size,mul_ite,mul_assoc]

variable [NeZero q]

def nz (x : Fin q) : ℝ := if x ≠ 0 then 1 else 0

lemma nz_mean (hq : 2 ≤ q) : 1/2 ≤ (flat (Fin q)).avg nz := by
  have he : univ.filter (fun x : Fin q => x ≠ 0) = univ.erase (0 : Fin q) := by ext; simp
  unfold nz
  rw [flat_indicator,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (NeZero.pos _)),one_mul]
  exact_mod_cast show q ≤ (q-1)*2 by omega

lemma nz_level (y : Word m q) :
    Bernoulli.count nz y = (level univ (plain y):ℝ) := by
  have he : univ ∩ bottom (plain y) = univ.filter (fun i => y i ≠ 0) := by
    ext; simp [plain]
  rw [level,he,card_filter,Nat.cast_sum]
  unfold Bernoulli.count nz
  apply sum_congr rfl; intro i _
  split <;> simp

lemma tail_words (q m b : ℕ) [NeZero q] :
    tail q m 0 b =
      (univ.filter fun y : Word m q => (b:ℝ) ≤ Bernoulli.count nz y).card := by
  let D := (univ : Finset (Fin m))
  have hd : D.card = m := by simp [D]
  have he : row D (0 : Word m q) 0 = univ.image plain := by
    symm
    apply eq_of_subset_of_card_le
    · intro P hp
      obtain ⟨y,_,rfl⟩ := mem_image.mp hp
      rw [plain_row]; simp [D,face]
    rw [card_image_of_injective _ plain_inj,row_card,hd,num_zero,card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hh := tail_card D (0 : Word m q) 0 b
  rw [he,hd,filter_image,card_image_of_injective _ plain_inj] at hh
  rw [← hh]
  congr 1
  apply filter_congr
  intro y _
  rw [nz_level]; exact Nat.cast_le.symm

lemma tail_large (hq : 2 ≤ q) (hm : 0 < m) :
    (1-16/(m:ℝ))*(q:ℝ)^m ≤ tail q m 0 (m/4) := by
  let P := flat (Word m q)
  let p := (flat (Fin q)).avg nz
  let A := fun y : Word m q => ((m/4:ℕ):ℝ) ≤ Bernoulli.count nz y
  have h0 : (m:ℝ) / 2 ≤ (m:ℝ)*p := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (nz_mean hq) (Nat.cast_nonneg _)
  have hb : ((m/4:ℕ):ℝ)*4 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 4
  have hv : P.avg (fun y => (Bernoulli.count nz y - (m:ℝ)*p)^2) ≤ m := by
    simpa only [Fintype.card_fin] using Bernoulli.count_var (I := Fin m) (Y := nz (q := q))
      (fun x => by unfold nz; split <;> simp) (rfl : (flat (Fin q)).avg nz = p)
  have he : ((m:ℝ)/4)^2 * (1-P.avg (fun y => if A y then 1 else 0)) ≤ (m:ℝ) := by
    apply le_trans _ hv
    rw [← P.const 1,← Covers.Law.sub,← Covers.Law.smul]
    apply P.mono
    intro y
    split
    · simp [sq_nonneg]
    next h =>
      have hx : Bernoulli.count nz y < ((m/4:ℕ):ℝ) := lt_of_not_ge h
      rw [sub_zero,mul_one,← neg_sq (Bernoulli.count nz y - _)]
      gcongr; linarith
  have he' : 1-16/(m:ℝ) ≤ P.avg (fun y => if A y then 1 else 0) := by
    have hmp : (0:ℝ) < m := Nat.cast_pos.mpr hm
    apply le_of_mul_le_mul_left _ (show 0 < ((m:ℝ)/4)^2 by positivity)
    field_simp
    apply le_of_mul_le_mul_left _ hmp
    linarith
  unfold P at he'
  rw [flat_indicator,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at he'
  rw [tail_words]
  have : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  exact (le_div_iff₀ (by positivity)).mp he'

theorem high_mass (hq : 2 ≤ q) (hl : l < d) :
    (1-16/((d-l:ℕ):ℝ))*number q d l ≤ tail q d l ((d-l)/4) := by
  rw [number,tail_factor q _ hl.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tail_large hq (by omega)) (Nat.cast_nonneg _)

end Cube
