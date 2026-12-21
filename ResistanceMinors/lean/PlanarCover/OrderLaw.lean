module
public import PlanarCover.PowerLaw
public import PlanarCover.ExtraBand
public import PlanarCover.WidthGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Sharp fixed-order leading coefficient, with finite additive errors. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Real
variable {k n : ℕ}

lemma cube_power (x : ℝ) (hx : 0 ≤ x) : (x^(4/3:ℝ))^3 = x^4 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem power_bounds (hk : 0 < k) :
    (k:ℝ)^(4/3:ℝ)/192 ≤ optimum k ∧ optimum k ≤ 5904*(k:ℝ)^(4/3:ℝ) := by
  have p : (0:ℝ) < optimum k := by linarith only [lower_optimum hk]
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [cube_power _ (by positivity)]
    exact power_lower hk
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,cube_power _ (by positivity)]
  exact power_upper hk

namespace Bands
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {a b : V}

theorem order_upper (sc : SimpleConnected G) (ne : a ≠ b) :
    (distance G a b : ℝ) * capacity G a b ≤
      (Fintype.card V:ℝ)^(4/3:ℝ)/12 + 2*Fintype.card V := by
  let C := capacity G a b
  let N : ℝ := Fintype.card V
  have z : 0 < C := capacity_pos sc ne
  have m : 2*C ≤ N := complete_bound ne
  have t : (0:ℝ) ≤ N^(4/3:ℝ) := by unfold N; positivity
  change (distance G a b:ℝ)*C ≤ N^(4/3:ℝ)/12+2*N
  by_cases w : distance G a b ≤ 4
  · have l : (distance G a b:ℝ) ≤ 4 := by exact_mod_cast w
    linarith only [mul_le_mul_of_nonneg_right l z.le,m,t]
  let s := distance G a b - 4
  have e : distance G a b = s+4 := by unfold s; omega
  obtain ⟨x,y,hx,hy,j,_,g⟩ := order_gap sc ne e
  have nn := widthGap_nn hx hy (Nat.cast_nonneg (α := ℝ) s) (inv_nonneg.mpr z.le)
  have a' : 0 ≤ N - 2 := by unfold N; linarith only [hx,hy,j]
  have g' : (12*(s:ℝ))^3 ≤ N^4 * (C⁻¹)^3 := by
    refine le_trans (b := (N-2)^4 * (C⁻¹)^3) (by exact sub_nonneg.mp (nn.trans g)) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a' (by linarith) _) (by positivity)
  have b : 12*(s:ℝ)*C ≤ N^(4/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) t
    rw [cube_power _ (by linarith only [a']),mul_pow]
    rwa [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos z 3)] at g'
  rw [e]
  push_cast
  linarith only [b,m]

lemma near_even_cube (h : 66 ≤ n) :
    ∃ u : ℕ, 2 ≤ u ∧ (2*u)^3+2 ≤ n ∧ n ≤ (2*u+3)^3 := by
  have ex : ∃ i : ℕ, n < (2*i)^3+2 :=
    ⟨n,by have := Nat.le_self_pow (by decide : 3 ≠ 0) (2*n); omega⟩
  let i := Nat.find ex
  have t : n < (2*i)^3+2 := Nat.find_spec ex
  have a : 3 ≤ i := by
    by_contra! l
    have := Nat.pow_le_pow_left (show 2*i ≤ 4 by omega) 3
    omega
  have z := Nat.find_min ex (show i-1 < i by omega)
  refine ⟨i-1,by omega,by omega,?_⟩
  rw [show 2*(i-1)+3 = 2*i+1 by omega]
  linarith only [t,Nat.zero_le (i^2),Nat.zero_le i]

lemma near_order {q : ℕ} (hi : n ≤ (q+3)^3) :
    (n:ℝ)^(4/3:ℝ)/12 - n ≤ (q:ℝ)^4/12 := by
  let t := (n:ℝ)^(1/3:ℝ)
  have p : 0 ≤ t := by unfold t; positivity
  have e : t^3 = (n:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have e' : (n:ℝ)^(4/3:ℝ) = t^4 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have b : t ≤ q+3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [e]
    exact_mod_cast hi
  rw [e',← e]
  have gap : 0 ≤ (t-q)^2*(3*t^2+2*t*q+q^2) := by positivity
  linarith only [gap,mul_nonneg (sub_nonneg.mpr b) (pow_nonneg p 3)]

theorem order_lower (hn : 66 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : V → Finset V),
      Fintype.card V = n ∧ SimpleConnected G ∧
      ∃ a b, a ≠ b ∧ (n:ℝ)^(4/3:ℝ)/12 - n <
        (distance G a b:ℝ) * capacity G a b := by
  obtain ⟨u,p,l,t⟩ := near_even_cube hn
  let v := n - ((2*u)^3+2)
  obtain ⟨sc,a,b,ne,e⟩ := any_padding u v p
  refine ⟨Extra u v,inferInstance,inferInstance,expanded u v,?_,sc,a,b,ne,?_⟩
  · rw [padded_area]
    unfold v
    omega
  · exact lt_of_le_of_lt (near_order t) (by simpa using e)

end Bands
end Cover.Voltage
end

