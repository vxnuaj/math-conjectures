import Covering.Three
import Covering.StarLift

/-! Slicing at the first crossing of the quadratic demand threshold.
The target density is real. We round once, before slicing and lifting. -/
open Real Classical
noncomputable section
namespace Cube
variable {n d q r l a t : ℕ} {p : ℝ}

lemma rounded_cost (hr : 64 ≤ r) (hq : 2 ≤ q) (hd : 0 < d)
    (ht : ((scale r q^9*d^2:ℕ):ℝ) ≤ p*(q:ℝ)^d) :
    (⌈p*(q:ℝ)^d⌉₊:ℝ)/(q:ℝ)^d ≤ (1+err r)*p := by
  have hh := many_r hr hq hd (le_refl (scale r q^9*d^2))
  have he := (freq hr hh).trans (mul_le_mul_of_nonneg_left ht (err_pos hr).le)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.ceil_lt_add_one (le_trans (Nat.cast_nonneg _) ht)]

lemma crossing (hr : 64 ≤ r) (hq : 2 ≤ q) (hp : p ≤ 1)
    (hd : 0 < d) (ht : ((scale r q^9*d^2:ℕ):ℝ) ≤ p*(q:ℝ)^d) :
    ∃ a : ℕ, 0 < a ∧ a ≤ d ∧ ((scale r q^9*a^2:ℕ):ℝ) ≤ p*(q:ℝ)^a ∧
      ⌈p*(q:ℝ)^a⌉₊ ≤ scale r q^11*a^2 := by
  let F := fun a : ℕ => 0 < a ∧ ((scale r q^9*a^2:ℕ):ℝ) ≤ p*(q:ℝ)^a
  have hx : ∃ a, F a := ⟨d,hd,ht⟩
  let a := Nat.find hx
  obtain ⟨ha,hh⟩ := Nat.find_spec hx
  refine ⟨a,ha,Nat.find_min' hx (show F d from ⟨hd,ht⟩),hh,?_⟩
  have hB := scale_pos hr hq
  change 0 < a at ha
  by_cases he : a = 1
  · rw [he,pow_one,one_pow,mul_one]
    apply le_trans _ ((scale_q hr q).trans (Nat.le_pow (by decide : 0 < 11)))
    exact Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp)
  have hx' : p*(q:ℝ)^(a-1) < ((scale r q^9*(a-1)^2:ℕ):ℝ) :=
    lt_of_not_ge fun h => Nat.find_min hx (show a-1 < a by omega) ⟨by omega,h⟩
  have he' : ⌈p*(q:ℝ)^a⌉₊ ≤ scale r q^9*(a-1)^2*q := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,show (q:ℝ)^a = (q:ℝ)^(a-1)*q by rw [← pow_succ,Nat.sub_add_cancel ha],
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx'.le (Nat.cast_nonneg _)
  apply he'.trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (scale_q hr q)).trans
    (by rw [← pow_succ]; exact Nat.pow_le_pow_right hB (by decide)))
    (Nat.pow_le_pow_left (Nat.sub_le ..) _)

def cutDim (r q : ℕ) := (12*r*q^(scale r q^13))^2

lemma before_crossing (hr : 64 ≤ r) (hq : 2 ≤ q) (hm : cutDim r q ≤ d)
    (ha : a < scale r q^13) (ht : 0 < a) (ht' : ((scale r q^9*a^2:ℕ):ℝ) ≤ p*(q:ℝ)^a) :
    12 / √(d:ℝ) ≤ err r * p := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hc := scale_pos hr hq
  have hh : 1 ≤ p*(q:ℝ)^a := le_trans
    (by exact_mod_cast (show 1 ≤ scale r q^9*a^2 from Nat.mul_pos (Nat.pow_pos hc) (Nat.pow_pos ht))) ht'
  have h : 12*(r:ℝ)*(q:ℝ)^a ≤ √(d:ℝ) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left (12*r)
      (Nat.pow_le_pow_right (by omega : 0 < q) ha.le)) 2) hm)
  have hpos : 0 < √(d:ℝ) := lt_of_lt_of_le (by positivity) h
  rw [err,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hpos hr']
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left (zero_le_one.trans hh) (by positivity)
  exact (le_trans (le_mul_of_one_le_right (show 0 ≤ 12*(r:ℝ) by positivity) hh)
    ((le_of_eq (show 12*(r:ℝ)*(p*(q:ℝ)^a) = p*(12*r*(q:ℝ)^a) by ring)).trans
      (mul_le_mul_of_nonneg_left h hp)))

variable [NeZero q]

theorem vertex_target (hr : 64 ≤ r) (hq : 2 ≤ q) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (hn : d ≤ n) (hm : cutDim r q ≤ d)
    (ht : ((scale r q^9*d^2:ℕ):ℝ) ≤ p*(q:ℝ)^d) :
    ∃ s : ℕ, p*(q:ℝ)^d ≤ s ∧ affordable (Fin n) q d 0 s ((1+11*err r)*p) := by
  have hk (j : ℕ) : ⌈p*(q:ℝ)^j⌉₊ ≤ q^j := by
    rw [Nat.ceil_le,Nat.cast_pow]
    exact mul_le_of_le_one_left (by positivity) hp.2
  obtain ⟨a,ha,had,hlo,hup⟩ := crossing hr hq hp.2 hd ht
  have he := err_pos hr
  have he' := err_low hr
  by_cases hs : a < scale r q^13
  · refine ⟨_,Nat.le_ceil _,(dense_vertex hq hd hn (hk d)).mono le_rfl ?_⟩
    linarith [rounded_cost hr hq hd ht, before_crossing hr hq hm hs ha hlo,mul_nonneg he.le hp.1]
  let s := ⌈p*(q:ℝ)^a⌉₊
  have hst : scale r q^9*a^2 ≤ s := Nat.cast_le.mp (hlo.trans (Nat.le_ceil _))
  have hB := scale_pos hr hq
  have hh := three (n := n) hr hq ha hst (by rw [num_zero]; exact hk a)
    (by simpa using le_of_not_gt hs) (by simpa using Nat.le_mul_of_pos_left a hB)
    (by simpa [s] using hup)
  refine ⟨q^(d-a)*s,?_,(hh.slice had).mono le_rfl ?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (p*(q:ℝ)^a)) (by positivity))
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel had]
  rw [frac_zero]
  apply (mul_le_mul_of_nonneg_left (rounded_cost hr hq ha hlo) (by positivity :
    0 ≤ 1+9*err r)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left he' he.le]) hp.1

end Cube
