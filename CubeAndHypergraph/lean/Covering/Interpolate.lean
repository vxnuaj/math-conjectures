import Covering.ProductPrice

/-! Polynomial cost in the row dimension and *logarithm* of the
alphabet size, uniformly over all feasible demands. -/
noncomputable section
open Real
namespace Cube.Alphabet
open Compress
variable {a d l u q n t : ℕ} [NeZero q]

theorem intermediate (hq : 2 ≤ q) (ha : 0 < a) (hn : a ≤ n) (hp : 0 < u)
    (hu : u ≤ q) : fee q n a 0 u ≤ 8112*(a:ℝ)^6*digits q*u := by
  obtain ⟨r,hr,hrq,hur,hl⟩ := root_choice ha hp hu
  by_cases hk : q/r < a
  · have h := small_quotient hr hrq hl hu hk
    have hc : u ≤ number q a 0 := by rw [num_zero]; exact hu.trans (Nat.le_self_pow ha.ne' q)
    apply (basic hq ha hn hp hc).trans
    have he : (q:ℝ) ≤ 2*(a:ℝ)^2 := by exact_mod_cast h
    have hg : (a:ℝ)^4 ≤ (a:ℝ)^6 :=
      pow_le_pow_right₀ (show 1 ≤ (a:ℝ) by exact_mod_cast ha) (by decide)
    calc
      _ ≤ 52*(a:ℝ)^2*(2*(a:ℝ)^2)*digits q*u := by gcongr
      _ = 104*(a:ℝ)^4*digits q*u := by ring
      _ ≤ _ := by gcongr; norm_num
  haveI : NeZero r := ⟨hr.ne'⟩
  haveI : NeZero (q/r) := ⟨by omega⟩
  apply (normalized hn (Nat.mul_div_le q r) (quotient_cost hr ha (by omega)) hur).trans
  have hn1 := fee_lower (Nat.zero_le a) hn (q := q/r) (show 1 ≤ number (q/r) a 0
    from number_pos (Nat.zero_le _))
  have : (0:ℝ) ≤ fee (q/r) n a 0 1 := (Nat.cast_nonneg _).trans hn1
  calc
    _ ≤ 3*(52*(a:ℝ)^4*u)*(52*(a:ℝ)^2*digits q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (coarse ha hn hl hur) (by norm_num))
        (fine ha hn (Nat.div_le_self q r)) this (by positivity)
    _ = _ := by ring

theorem interpolate (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n) (ht : 0 < t)
    (hu : t ≤ number q d l) :
    fee q n d l t ≤ 24336*(d:ℝ)^6*digits q*t := by
  have hd : 0 < d := by omega
  by_cases hk : 2*t ≤ d.choose l
  · apply (small_demand hq hd hl.le hn ht (by omega) (by omega)).trans
    have hr : (d:ℝ)^2 ≤ (d:ℝ)^6 :=
      pow_le_pow_right₀ (show 1 ≤ (d:ℝ) by exact_mod_cast hd) (by decide)
    gcongr
    norm_num
  obtain ⟨j,hj,u,hp,hb,lo,hi⟩ := crossing (q := q) (m := d-l)
    (K := d.choose l) (by omega) ht (by omega) hu
  let a := d-l-j
  have ha : 0 < a := by unfold a; omega
  have had : a ≤ d := by unfold a; omega
  have han : a ≤ n-l := by unfold a; omega
  have hq' : u ≤ number q a 0 := by
    rw [num_zero]; exact hb.trans (Nat.le_self_pow ha.ne' q)
  have hv := ((density_bound han (Nat.zero_le _) hq').mp le_rfl).slice
    (show a ≤ d-l from Nat.sub_le ..)
  rw [show d-l-a = j by unfold a; omega] at hv
  have hh := hv.stars_lift (n := n) (l := l) (d := d)
  rw [← mul_assoc] at hh
  apply (fee_upper hl.le hn hu (hh.mono lo le_rfl)).trans
  have hi' : (d.choose l:ℝ)*q^j*u ≤ 3*(t:ℝ) := by exact_mod_cast hi
  calc
    _ = (d.choose l:ℝ)*q^j*fee q (n-l) a 0 u := by
      rw [fee,num_zero,number,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
        show (q:ℝ)^(d-l) = (q:ℝ)^j*q^a by rw [← pow_add,show j+a=d-l by unfold a;omega]]
      ring
    _ ≤ (d.choose l:ℝ)*q^j*(8112*(a:ℝ)^6*digits q*u) :=
      mul_le_mul_of_nonneg_left (intermediate hq ha han hp hb) (by positivity)
    _ = 8112*(a:ℝ)^6*digits q*((d.choose l:ℝ)*q^j*u) := by ring
    _ ≤ 8112*(d:ℝ)^6*digits q*(3*t) := by gcongr
    _ = _ := by ring

end Cube.Alphabet
