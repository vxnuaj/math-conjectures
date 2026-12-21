import Covering.Sampling

/-! Finite laws and a coordinate resampling identity for independent sums. -/
open Finset Real
noncomputable section
namespace Covers

structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace Law
variable {X : Type} [Fintype X] (P : Law X)

def avg (g : X → ℝ) := ∑ x, P.p x * g x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : P.avg f = P.avg g :=
  congrArg P.avg (funext h)

@[simp] theorem const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem add (f g : X → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem smul (a : ℝ) (f : X → ℝ) : P.avg (fun x => a * f x) = a * P.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mul (f : X → ℝ) (a : ℝ) : P.avg (fun x => f x * a) = P.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem div (f : X → ℝ) (a : ℝ) : P.avg (fun x => f x / a) = P.avg f / a := by
  simp only [div_eq_mul_inv, P.mul]

theorem sum_avg {I : Type} [Fintype I] (f : I → X → ℝ) :
    P.avg (fun w => ∑ i, f i w) = ∑ i, P.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

theorem le {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : P.avg f ≤ a :=
  (P.mono h).trans_eq (P.const a)

theorem ge {f : X → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ P.avg f :=
  (P.const a).symm.le.trans (P.mono h)

theorem abs_sq (f : X → ℝ) : P.avg (fun x => |f x|) ^ 2 ≤ P.avg (fun x => f x ^ 2) := by
  let a := P.avg fun x => |f x|
  have h := P.nn (f := fun x => f x ^ 2 - 2 * a * |f x| + a ^ 2) fun x => by
    nlinarith [sq_nonneg (|f x| - a), sq_abs (f x)]
  rw [P.add, P.sub, P.smul, P.const] at h
  dsimp [a] at h
  nlinarith

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  (Q : ∀ i, Law (Ω i))

def joint : Law (∀ i, Ω i) where
  p w := ∏ i, (Q i).p (w i)
  nonneg w := prod_nonneg fun i _ => (Q i).nonneg (w i)
  total := by rw [← Fintype.prod_sum]; simp [total]

/-- A function unchanged by resampling coordinate i factors from any statistic at i. -/
theorem factor (i : I) (g : Ω i → ℝ) (h : (∀ j, Ω j) → ℝ)
    (hh : ∀ w a, h (Function.update w i a) = h w) :
    (joint Q).avg (fun w => g (w i) * h w) = (Q i).avg g * (joint Q).avg h := by
  let U := (∀ j, Ω j) × Ω i
  let swap : U → U := fun u => (Function.update u.1 i u.2, u.1 i)
  have hs : Function.Involutive swap := by
    intro u
    simp [swap]
  let F := fun u : U => (joint Q).p u.1 * (Q i).p u.2 * (g (u.1 i) * h u.1)
  have hw (w : ∀ j, Ω j) (a : Ω i) :
      (joint Q).p (Function.update w i a) * (Q i).p (w i) =
        (joint Q).p w * (Q i).p a := by
    simp only [joint]
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => (Q j).p (w j))
      (mem_univ i), Function.update_self]
    have he : (∏ j ∈ univ.erase i, (Q j).p (Function.update w i a j)) =
        ∏ j ∈ univ.erase i, (Q j).p (w j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, mul_right_comm]
  calc
    _ = ∑ u : U, F u := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro w _
      dsimp [F]
      rw [← sum_mul, ← mul_sum, (Q i).total, mul_one]
    _ = ∑ u : U, F (swap u) := (Equiv.sum_comp (hs.toPerm) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, mul_comm ((Q i).avg g)]
      unfold avg
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      dsimp [F, swap]
      rw [hw, hh, Function.update_self]
      ring

theorem marginal (i : I) (g : Ω i → ℝ) :
    (joint Q).avg (fun w => g (w i)) = (Q i).avg g := by
  simpa using factor Q i g (fun _ => 1) (fun _ _ => rfl)

variable (Y : ∀ i, Ω i → ℝ)
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
def totalSum (w : ∀ i, Ω i) := ∑ i, Y i (w i)

def rest (i : I) (w : ∀ j, Ω j) := ∑ j ∈ univ.erase i, Y j (w j)

omit [∀ i, Fintype (Ω i)] in
theorem update_rest (i : I) (w : ∀ j, Ω j) (a : Ω i) :
    rest Y i (Function.update w i a) = rest Y i w := by
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

omit [∀ i, Fintype (Ω i)] in
theorem split_sum (i : I) (w : ∀ j, Ω j) :
    totalSum Y w = Y i (w i) + rest Y i w :=
  (add_sum_erase _ _ (mem_univ i)).symm

def variance := ∑ i, (Q i).avg (fun a => Y i a ^ 2)

omit [DecidableEq I] in
theorem var_nn : 0 ≤ variance Q Y :=
  sum_nonneg fun i _ => (Q i).nn fun _ => sq_nonneg _

variable (h0 : ∀ i, (Q i).avg (Y i) = 0)
include h0
theorem cross (i : I) :
    (joint Q).avg (fun w => Y i (w i) * totalSum Y w) = (Q i).avg (fun a => Y i a ^ 2) := by
  calc
    _ = (joint Q).avg (fun w => Y i (w i) ^ 2 + Y i (w i) * rest Y i w) :=
      (joint Q).congr fun w => by rw [split_sum Y i]; ring
    _ = _ := by
      rw [add, marginal Q i (fun a => Y i a ^ 2), factor Q i (Y i) _ (update_rest Y i), h0]
      ring

theorem moment :
    (joint Q).avg (fun w => totalSum Y w ^ 2) = variance Q Y := by
  have h (w) : totalSum Y w ^ 2 = ∑ i, Y i (w i) * totalSum Y w := by
    rw [← sum_mul]; exact sq _
  simp_rw [h]
  rw [sum_avg _ (fun i w => Y i (w i) * totalSum Y w)]
  exact sum_congr rfl fun i _ => cross Q Y h0 i

theorem rest_moment (i : I) :
    (joint Q).avg (fun w => rest Y i w ^ 2) =
      variance Q Y - (Q i).avg (fun a => Y i a ^ 2) := by
  have h (w) : rest Y i w ^ 2 =
      totalSum Y w ^ 2 - 2 * (Y i (w i) * totalSum Y w) + Y i (w i) ^ 2 := by
    rw [split_sum Y i]; ring
  simp_rw [h]
  rw [add, sub, smul, moment Q Y h0, cross Q Y h0, marginal Q i (fun a => Y i a ^ 2)]
  ring
end Law
end Covers
