import Covering.Compression
import Covering.Few

/-! A polynomial upper bound for every demand and every alphabet.
The factor q is the cost of crossing a power threshold once. -/
noncomputable section
open Real
namespace Cube.Compress

variable {q n d l t m j K : ℕ} [NeZero q] {p : ℝ}

lemma fee_upper (hl : l ≤ d) (hn : d ≤ n) (ht : t ≤ number q d l)
    (ha : affordable (Fin n) q d l t p) : fee q n d l t ≤ number q d l * p :=
  mul_le_mul_of_nonneg_left ((density_bound hn hl ht).mpr ha) (by positivity)

lemma fee_lower (hl : l ≤ d) (hn : d ≤ n) (ht : t ≤ number q d l) :
    (t:ℝ) ≤ fee q n d l t := by
  have h := density_ge hn hl ht
  rw [div_le_iff₀ (Nat.cast_pos.mpr (number_pos hl)),mul_comm] at h
  exact h

omit [NeZero q] in
lemma power_cross (hq : 2 ≤ q) (hk : K ≤ 2*t) (ht : t ≤ K*q^m) :
    ∃ j ≤ m, t ≤ K*q^j ∧ K*q^j ≤ q*t := by
  have e : ∃ j, t ≤ K*q^j := ⟨m,ht⟩
  let j := Nat.find e
  refine ⟨j,Nat.find_min' e ht,Nat.find_spec e,?_⟩
  by_cases hz : j = 0
  · rw [hz,pow_zero,mul_one]
    exact hk.trans (Nat.mul_le_mul_right _ hq)
  have hj : K*q^(j-1) < t := lt_of_not_ge (Nat.find_min e (show j-1 < j by omega))
  apply le_trans _ (Nat.mul_le_mul_left q hj.le)
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (show 1 ≤ j by omega)]

omit [NeZero q] in
lemma digits_le (hq : 2 ≤ q) : digits q ≤ q := Nat.log_lt_self _ (by omega)

lemma small_demand (hq : 2 ≤ q) (hd : 0 < d) (hl : l ≤ d) (hn : d ≤ n)
    (ht : 0 < t) (hk : 2*t ≤ d.choose l+2) (hh : t ≤ d.choose l) :
    fee q n d l t ≤ 52*(d:ℝ)^2*digits q*t := by
  have h := few (Fin n) hq hd hl hh hk
  have hu : t ≤ number q d l := hh.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _)))
  apply (fee_upper hl hn hu h).trans
  rw [mul_div_cancel₀ _ (show (number q d l:ℝ) ≠ 0 by exact_mod_cast (number_pos hl).ne')]
  have hb : (1:ℝ) ≤ budget q d := by exact_mod_cast (show 1 ≤ budget q d from
    (Nat.one_le_iff_ne_zero.mpr (ne_of_gt ((by decide : 0 < 2).trans_le (budget_ge hq hd)))))
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he : (budget q d:ℝ) = (d:ℝ)^2*digits q := by simp [budget]
  rw [mul_assoc (52:ℝ) _ (digits q:ℝ),← he]
  nlinarith

lemma one_price (hq : 2 ≤ q) (hd : 0 < d) (hl : l ≤ d) (hn : d ≤ n) :
    fee q n d l 1 ≤ 52*(d:ℝ)^2*digits q := by
  simpa only [Nat.cast_one,mul_one] using small_demand hq hd hl hn
    (by decide : 0 < 1) (by omega) (Nat.choose_pos hl)

lemma vertex_basic (hq : 2 ≤ q) (hd : 0 < d) (hm : m ≤ d) (n : ℕ) :
    affordable (Fin n) q m 0 1 (52*(d:ℝ)^2*digits q/(q:ℝ)^m) := by
  have hq' : 0 < q := by omega
  have ed : (1:ℝ) ≤ d := by exact_mod_cast hd
  have eq : (2:ℝ) ≤ digits q := by exact_mod_cast digits_ge hq
  by_cases hz : m = 0
  · apply (full _ (number_pos (Nat.zero_le m))).mono le_rfl
    rw [hz,pow_zero,div_one]
    nlinarith [mul_le_mul_of_nonneg_right eq (sq_nonneg (d:ℝ))]
  have hs := few (Fin n) hq (show 0 < m by omega) (Nat.zero_le m)
    (Nat.choose_pos (Nat.zero_le m)) (by omega)
  apply hs.mono le_rfl
  rw [num_zero,Nat.cast_pow,Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (budget q m:ℝ) ≤ (d:ℝ)^2*digits q := by
    unfold budget; push_cast; gcongr
  nlinarith [mul_le_mul_of_nonneg_right eq (sq_nonneg (d:ℝ))]


theorem basic (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n) (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ 52*(d:ℝ)^2*q*digits q*t := by
  have hd : 0 < d := by omega
  by_cases hk : 2*t ≤ d.choose l
  · apply (small_demand hq hd hl.le hn ht (by omega) (by omega)).trans
    have h : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h)
        (by positivity)) (by positivity)
  obtain ⟨j,hj,lo,hi⟩ := power_cross (K := d.choose l) (m := d-l) hq (le_of_not_ge hk) hu
  let a := d-l-j
  have ha : a ≤ d-l := Nat.sub_le ..
  have h := (vertex_basic hq hd (ha.trans (Nat.sub_le ..)) (n-l)).slice ha
  rw [show d-l-a = j by unfold a; omega,mul_one] at h
  have b := h.stars_lift (n := n) (l := l) (d := d)
  apply (fee_upper hl.le hn hu (b.mono lo le_rfl)).trans
  have hq' : 0 < q := by omega
  rw [number,Nat.cast_mul,Nat.cast_pow,show (q:ℝ)^(d-l) = (q:ℝ)^j*q^a by
    rw [← pow_add,show j+a=d-l by unfold a; omega]]
  have hhi : (d.choose l:ℝ)*q^j ≤ q*(t:ℝ) := by exact_mod_cast hi
  calc
    _ = (d.choose l:ℝ)*q^j*(52*(d:ℝ)^2*digits q) := by field_simp
    _ ≤ q*(t:ℝ)*(52*(d:ℝ)^2*digits q) := by gcongr
    _ = _ := by ring

end Cube.Compress
