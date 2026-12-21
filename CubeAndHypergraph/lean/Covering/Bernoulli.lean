import Covering.Uniform
import Covering.Concentration

/-! A direct finite summation-by-parts bound for Bernoulli sums.
It controls rounded level sets and also gives a simple mass estimate for
the high levels used by the anchor construction. -/
open Real Finset Covers Covers.Law
noncomputable section
namespace Cube.Bernoulli

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    {Y : X → ℝ} {p : ℝ}

def count (Y : X → ℝ) (w : I → X) := ∑ i, Y (w i)

lemma count_var (hy : ∀ x, Y x = 0 ∨ Y x = 1) (hp : (flat X).avg Y = p) :
    (flat (I → X)).avg (fun w => (count Y w - Fintype.card I * p)^2) ≤ Fintype.card I := by
  let A := fun _ : I => Y
  have he : μ (fun _ : I => X) A = Fintype.card I * p := by
    simp [μ,A,hp]
  have ha : ∀ i x, A i x ∈ Set.Icc (0:ℝ) 1 := by
    intro i x
    rcases hy x with h|h <;> simp [A,h]
  rw [← he]
  exact (var_total (fun _ => X) A).le.trans (by simpa using var_bound (fun _ => X) A ha)

def smooth (p : ℝ) (f : ℝ → ℝ) (t : ℝ) := (1-p)*f t+p*f (t+1)

lemma one_step (hy : ∀ x, Y x = 0 ∨ Y x = 1) (hp : (flat X).avg Y = p)
    (f : ℝ → ℝ) (i : I) :
    (flat (I → X)).avg (fun w => (Y (w i)-p)*smooth p f (count Y w)) =
    p*(1-p) * (flat (I → X)).avg (fun w => f (count Y w+1)-f (count Y w)) := by
  let A := fun _ : I => Y
  let R := fun w => f (rest A i w + 1)
  have h : (flat (I → X)).avg (fun w => (Y (w i)-p)*R w) = 0 := by
    rw [flat_prod (fun _ : I => X),factor _ i (fun a => Y a - p) R]
    · rw [Law.sub,Law.const,hp,sub_self,zero_mul]
    intro w a; unfold R; rw [update_rest]
  rw [← Law.smul,← sub_eq_zero,← Law.sub,← h]
  apply Law.congr
  intro w
  have he : count Y w = Y (w i) + rest A i w := split_sum A i w
  rw [he]
  unfold smooth R
  rcases hy (w i) with e|e
  · rw [e,zero_add]; ring
  rw [e,add_comm (1:ℝ)]; ring

theorem summation (hy : ∀ x, Y x = 0 ∨ Y x = 1) (hp : (flat X).avg Y = p)
    (f : ℝ → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Fintype.card I * (p*(1-p)) *
      |(flat (I → X)).avg (fun w => f (count Y w+1)-f (count Y w))| ≤
        √(Fintype.card I : ℝ) := by
  let P := flat (I → X)
  let S := fun w : I → X => count Y w - Fintype.card I * p
  have hl : 0 ≤ p := hp ▸ (flat X).nn (f := Y)
    (fun x => by rcases hy x with h|h <;> simp [h])
  have hu : p ≤ 1 := hp ▸ (flat X).le (f := Y)
    (fun x => by rcases hy x with h|h <;> simp [h])
  have h : P.avg (fun w => S w * smooth p f (count Y w)) =
      Fintype.card I * (p*(1-p)) * P.avg (fun w => f (count Y w+1)-f (count Y w)) := by
    have he (w) : S w * smooth p f (count Y w) =
        ∑ i, (Y (w i)-p) * smooth p f (count Y w) := by
      rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]; rfl
    simp_rw [he]
    rw [Law.sum_avg P (fun i w => (Y (w i)-p)*smooth p f (count Y w))]
    unfold P
    simp_rw [one_step hy hp f]
    rw [sum_const,card_univ,nsmul_eq_mul]; ring
  rw [← abs_of_nonneg (show 0 ≤ (Fintype.card I : ℝ) * (p*(1-p)) from
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hl (sub_nonneg.mpr hu))),← abs_mul,← h]
  apply le_trans _ (le_sqrt_of_sq_le ((P.abs_sq S).trans (count_var hy hp)))
  apply P.abs_avg_le
  intro w
  have hb (t) : |smooth p f t| ≤ 1 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hu) (hf t).1
    have h2 := mul_nonneg hl (hf (t+1)).1
    rw [abs_le,smooth]
    constructor
    · linarith
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hu) (hf t).2,
      mul_le_of_le_one_right hl (hf (t+1)).2]
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

def accept (u x : ℝ) := ⌊u*x⌋ < ⌊u*(x+1)⌋

open Classical

lemma rounded (hu : u ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    (if accept u x then (1:ℝ) else 0) =
      u - (Int.fract (u*(x+1))-Int.fract (u*x)) := by
  have hm : ⌊u*x⌋ ≤ ⌊u*(x+1)⌋ := Int.floor_mono (by linarith [hu.1])
  have hb : ⌊u*(x+1)⌋ ≤ ⌊u*x⌋+1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [hu.2])
  unfold accept Int.fract
  split
  next h => rw [show ⌊u*(x+1)⌋ = ⌊u*x⌋+1 by omega,Int.cast_add,Int.cast_one]; ring
  next h => rw [show ⌊u*(x+1)⌋ = ⌊u*x⌋ by omega]; ring

theorem discrepancy (hy : ∀ x, Y x = 0 ∨ Y x = 1) (hp : (flat X).avg Y = p)
    (hv : 1/6 ≤ p*(1-p)) (hi : 0 < Fintype.card I)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    |(flat (I → X)).avg (fun w => if accept u (a+count Y w) then 1 else 0) - u| ≤
      6 / √(Fintype.card I : ℝ) := by
  let f := fun x => Int.fract (u*(a+x))
  have hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1 :=
    fun _ => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he (w : I → X) : (if accept u (a+count Y w) then (1:ℝ) else 0) =
      u - (f (count Y w+1)-f (count Y w)) := by rw [rounded hu,add_assoc]
  simp_rw [he]
  rw [Law.sub,Law.const,sub_right_comm,sub_self,zero_sub,abs_neg]
  let r := (Fintype.card I : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr hi
  apply le_of_mul_le_mul_left _ (show 0 < r*(1/6) by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hr.le) (abs_nonneg _))
  apply (summation hy hp f hf).trans
  change √r ≤ r*(1/6) * (6/√r)
  have he' := sq_sqrt hr.le
  field_simp; linarith

end Cube.Bernoulli
