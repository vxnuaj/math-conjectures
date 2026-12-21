import Extension
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
structure Dist (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
namespace Dist
variable {A B : Type} [Fintype A] [Fintype B]
def avg (w : Dist A) (f : A → ℝ) : ℝ := ∑ x, w.p x * f x
def mass (w : Dist A) (P : A → Prop) : ℝ := w.avg (fun x => if P x then 1 else 0)

theorem mono (w : Dist A) {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    w.avg f ≤ w.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (w.nn x)

theorem nonneg (w : Dist A) {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ w.avg f :=
  sum_nonneg fun x _ => mul_nonneg (w.nn x) (h x)

@[simp] theorem const (w : Dist A) (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,w.total,one_mul]

theorem add (w : Dist A) (f g : A → ℝ) :
    w.avg (fun a => f a + g a) = w.avg f + w.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem mul (w : Dist A) (f : A → ℝ) (c : ℝ) :
    w.avg (fun a => c * f a) = c * w.avg f := by
  simp only [avg,mul_left_comm _ c,mul_sum]

theorem swap (w : Dist A) (v : Dist B) (f : A → B → ℝ) :
    w.avg (fun a => v.avg (f a)) = v.avg (fun b => w.avg (fun a => f a b)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mass_nn (w : Dist A) (P : A → Prop) : 0 ≤ w.mass P :=
  w.nonneg fun x => by split <;> norm_num

theorem mass_mono (w : Dist A) {P Q : A → Prop} (h : ∀ x, P x → Q x) :
    w.mass P ≤ w.mass Q :=
  w.mono fun x => by
    have := h x
    split_ifs <;> norm_num
    tauto

theorem mass_add (w : Dist A) {P Q R : A → Prop} (h : ∀ x, P x → Q x ∨ R x) :
    w.mass P ≤ w.mass Q + w.mass R := by
  unfold mass
  rw [← add]
  apply w.mono
  intro x
  have := h x
  split_ifs <;> norm_num
  tauto

def tensor {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
    (w : ∀ i, Dist (V i)) : Dist (Point V) where
  p x := ∏ i, (w i).p (x i)
  nn x := prod_nonneg fun _ _ => Dist.nn _ _
  total := by
    rw [← Fintype.prod_sum (fun i => (w i).p)]
    simp [Dist.total]
end Dist
end Ferrers.Stab
