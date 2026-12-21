import Covering.CodeTarget
import Covering.CodeCost
import Covering.CodeRound

/-! Uniform finite bound assuming the elementary syndrome construction.
The construction itself is supplied in VandermondeCode. -/
noncomputable section
open Real
namespace Cube.Code
open Compress

variable {q d n l t R k : ℕ}

lemma padding (hr : 64 ≤ R) (hd : R ≤ d) {X : ℝ} (h : (t:ℝ) ≤ X) :
    (1+2*err R)*((1+6*err R)*(1+2*err R)*X)+t/(d:ℝ)^2 ≤ (1+11*err R)*X := by
  have rp : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have dp : 0 < d := by omega
  have ep := err_pos hr
  have he := err_low hr
  have xp := (Nat.cast_nonneg t).trans h
  have ec : (1+2*err R)*((1+6*err R)*(1+2*err R))+(err R)^2 ≤ 1+11*err R := by
    nlinarith only [ep,mul_le_mul_of_nonneg_left he ep.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg (err R))]
  have hc : (t:ℝ)/d^2 ≤ (err R)^2*X := by
    rw [err,div_pow,one_pow,one_div,inv_mul_eq_div]
    gcongr
  apply (add_le_add le_rfl hc).trans
  linarith only [mul_le_mul_of_nonneg_right ec xp]

lemma capacity_ratio (hr : 0 < k)
    (hq : (q:ℝ)^(d-l)/((d:ℝ)^4*k)^(d-l) ≤ 1+2*err R)
    (hd : 0 < d) :
    (number q d l:ℝ) ≤ (1+2*err R)*((number (d^4) d l:ℝ)*k^(d-l)) := by
  rw [div_le_iff₀ (by positivity),mul_pow,← pow_mul] at hq
  simp only [number,Nat.cast_mul,Nat.cast_pow,← pow_mul]
  exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans_eq (by ring)

variable [NeZero q]

lemma large (hr : 64 ≤ R) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : beginAt R ≤ d) (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2))
    (hz : d^12 < digits q)
    (codes : ∀ L b : ℕ, 0 < L → 0 < b → ∀ f : Fin n → Fin (2^L),
      available f (d-l) (b^L)) :
    fee q n d l t ≤ (1+11*err R)*target d (d-l) t := by
  have dp : 0 < d := by omega
  have h1 := (max_le_iff.mp hs).1
  have rd : R ≤ d := by omega
  obtain ⟨L,b,hL,hb,hp,hk,he⟩ := parameters hr rd hq hz (show d-l ≤ d by omega)
  let k := b^L
  have kp : 0 < k := Nat.pow_pos hb
  haveI : NeZero k := ⟨kp.ne'⟩
  haveI : NeZero (d^4) := ⟨by positivity⟩
  have ep := err_pos hr
  have tg := target_ge d (d-l) t
  have tp := (Nat.cast_nonneg t).trans tg
  have he' : (q:ℝ)^(d-l)/((↑(d^4:ℕ):ℝ)*k)^(d-l) ≤ 1+2*err R := by
    simpa only [k,Nat.cast_pow] using he
  rcases le_or_gt t (number (d^4) d l*k^(d-l)) with h|h
  · obtain ⟨u,v,up,ub,vb,tb,ec⟩ := divide ht h
    have hh := transfer hq hl hd hn ht hu hk vb ub tb hp (codes L b hL hb)
    have hm := core_split hr hl hd hn hs ht up ub ec
    apply hh.trans
    rw [mul_assoc]
    apply le_trans _ (padding hr rd tg)
    apply add_le_add _ le_rfl
    have ff := (Nat.cast_nonneg u).trans (fee_lower hd.le hn ub)
    exact mul_le_mul he' hm (mul_nonneg ff (Nat.cast_nonneg _)) (by positivity)
  have hnu := hu.trans (pair_le q hl hd.le)
  apply (fee_upper hd.le hn hnu (full _ hnu)).trans
  rw [mul_one]
  apply (capacity_ratio kp (by simpa only [Nat.cast_pow] using he') dp).trans
  exact mul_le_mul (by linarith) ((show (number (d^4) d l:ℝ)*k^(d-l) ≤ t by
    exact_mod_cast h.le).trans tg) (by positivity) (by positivity)

theorem all_prices (hr : 64 ≤ R) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : beginAt R ≤ d) (ht : 0 < t) (hu : t ≤ number q d l)
    (codes : ∀ L b : ℕ, 0 < L → 0 < b → ∀ f : Fin n → Fin (2^L),
      available f (d-l) (b^L)) :
    fee q n d l t ≤ (1+11*err R)*target d (d-l) t := by
  have ep := err_pos hr
  have tg := target_ge d (d-l) t
  have tp := (Nat.cast_nonneg t).trans tg
  obtain ⟨h1,h2⟩ := max_le_iff.mp hs
  by_cases h : t ≤ number q (d-2) (l-2)
  · by_cases hz : digits q ≤ d^12
    · apply (sparse_log (j:=0) hq (by omega) hd hn ht h).trans
      apply (small_price hr h1 (gap_upper (hl.trans hd.le) (Nat.succ_pos _) hz (d-l))).trans
      exact mul_le_mul_of_nonneg_right (by linarith) tp
    exact large hr hq hl hd hn hs ht h (by omega) codes
  apply ((fee_le hd.le).mpr (above_cap hr hq hl hd hn hu h2 (by omega))).trans
  exact mul_le_mul (by linarith) tg (by positivity) (by positivity)

end Cube.Code
