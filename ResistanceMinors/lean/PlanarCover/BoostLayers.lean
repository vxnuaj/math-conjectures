module
public import PlanarCover.BoostSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Double the nonterminal layers of the fixed-order construction.
The shorter effective end edges compensate for the change of scale. -/
@[expose] public section
namespace Cover.Voltage.Bands
open Finset Strip
variable {u i : ℕ}

def wide (u i : ℕ) := if i = 0 ∨ i = 2*u+3 then 1 else
    if i = 1 ∨ i = 2*u+2 then 4*u^3 else 4*u^2

lemma wide_pos (p : 4 ≤ u) (i : ℕ) : 0 < wide u i := by
  have v : 0 < u := by omega
  unfold wide; split_ifs <;> positivity

lemma wide_mid (l : 2 ≤ i) (h : i ≤ 2*u+1) : wide u i = 4*u^2 := by
  unfold wide
  split_ifs <;> omega

lemma wide_in (u : ℕ) : wide u 1 = 4*u^3 ∧ wide u (2*u+2) = 4*u^3 := by
  unfold wide
  constructor <;> rw [if_neg (by omega),if_pos (by omega)]

lemma wide_out (u : ℕ) : wide u 0 = 1 ∧ wide u (2*u+3) = 1 := by
  simp [wide]

lemma wide_order (u : ℕ) :
    Fintype.card (Pts (2*u+3) (wide u)) = 2*(2*u)^3+2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (wide u),split_sum (wide u) (2*u),(wide_out u).1,
    (wide_out u).2,(wide_in u).1,(wide_in u).2]
  rw [sum_congr (s₂ := range (2*u)) (g := fun _ => 4*u^2) rfl
    (fun i hi => wide_mid (by omega) (by rw [mem_range] at hi; omega))]
  rw [sum_const,card_range,smul_eq_mul]
  ring

private lemma price {q a : ℚ} (h : 8 ≤ q) (l : 1 ≤ a) (_b : a < 2)
    (v : (4*q+1)*(2-a) ≤ 1) :
    2*(1/(q^3/2)/a)+2*(1/(q^3/2*q^2))+(q-1)*(1/(q^2*q^2)) ≤ 3/q^3 := by
  have p : 0 < q := by linarith
  have z : 0 < a := by linarith
  have u : q*(4-2*a) ≤ a/2 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right u p.le,mul_le_mul_of_nonneg_right h z.le]

lemma wide_value (h : 4 ≤ u) :
    let q := 2*(u:ℚ)
    ∑ i ∈ range (2*u+3), step (wide u) i / weight (c (4*(2*u))) (2*u+2) i =
      4/(c (4*(2*u))*q^3) + 4/q^5 + (q-1)/q^4 := by
  dsimp only
  let v := 2*u-1
  have d : 2*u+3 = v+4 := by unfold v; omega
  rw [d,split_sum]
  have z (i) (hi : i ∈ range v) :
      step (wide u) (i+2) / weight (c (4*(2*u))) (2*u+2) (i+2) =
      1/((4*(u:ℚ)^2)*(4*(u:ℚ)^2)) := by
    rw [mem_range] at hi
    unfold v at hi
    rw [step,wide_mid (by omega) (by omega),wide_mid (by omega) (by omega),
        weight,if_neg (by omega),div_one]
    push_cast
    rfl
  rw [sum_congr rfl z,sum_const,card_range,nsmul_eq_mul]
  have eq : (v:ℚ) = 2*(u:ℚ)-1 := by
    unfold v;rw [Nat.cast_sub (by omega)];push_cast;rfl
  rw [eq,show v+2=2*u+1 by unfold v; omega,show v+3=2*u+2 by unfold v; omega]
  have hl : weight (c (4*(2*u))) (2*u+2) 1 = 1 := if_neg (by omega)
  have hr : weight (c (4*(2*u))) (2*u+2) (2*u+1) = 1 := if_neg (by omega)
  rw [hl,hr,div_one,div_one]
  simp only [step,Nat.zero_add,(wide_out u).1,(wide_out u).2,(wide_in u).1,(wide_in u).2,
    wide_mid (u := u) (i := 2) (by omega) (by omega),
    wide_mid (u := u) (i := 2*u+1) (by omega) le_rfl,weight,true_or,or_true,if_true]
  push_cast
  have up : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have cp := c_pos (4*(2*u))
  field_simp
  ring

lemma wide_sum (h : 4 ≤ u) :
    ∑ i ∈ range (2*u+3), step (wide u) i / weight (c (4*(2*u))) (2*u+2) i
       ≤ 3/(2*(u:ℚ))^3 := by
  rw [wide_value h]
  obtain ⟨l,a,b⟩ := c_bounds (4*(2*u))
  push_cast at b
  have q : 8 ≤ 2*(u:ℚ) := by exact_mod_cast (show 8 ≤ 2*u by omega)
  have t := price q l a b
  apply le_trans _ t
  apply le_of_eq
  have up : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have cp := c_pos (4*(2*u))
  field_simp
  ring

end Cover.Voltage.Bands
