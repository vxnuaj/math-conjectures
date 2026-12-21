import Repair.Law
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Dist
variable {A B : Type} [Fintype A] [Fintype B]

theorem mono' (w : Dist A) {f g : A → ℝ} (h : ∀ x, 0 < w.p x → f x ≤ g x) :
    w.avg f ≤ w.avg g := by
  apply sum_le_sum
  intro x _
  rcases (w.nn x).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem congr (w : Dist A) {f g : A → ℝ} (h : ∀ x, f x = g x) : w.avg f = w.avg g :=
  congrArg w.avg (funext h)

theorem upper (w : Dist A) {f : A → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    w.avg f ≤ c := (w.mono (g := fun _ => c) h).trans_eq (w.const c)

theorem single (w : Dist A) {f : A → ℝ} (h : ∀ x, 0 ≤ f x) (x : A) :
    w.p x * f x ≤ w.avg f :=
  single_le_sum (f := fun y => w.p y * f y) (fun _ _ => mul_nonneg (w.nn _) (h _)) (mem_univ x)

theorem mass_le_one (w : Dist A) (P : A → Prop) : w.mass P ≤ 1 :=
  w.upper fun _ => by split <;> norm_num

theorem atom_le (w : Dist A) {P : A → Prop} {x : A} (h : P x) :
    w.p x ≤ w.mass P := by
  simpa only [if_pos h,mul_one,mass] using
    w.single (f := fun y => if P y then 1 else 0) (fun _ => by split <;> norm_num) x

theorem scale (w : Dist A) (P : A → Prop) (c : ℝ) :
    w.avg (fun x => if P x then c else 0) = c * w.mass P := by
  simp only [mass,← mul,mul_ite,mul_one,mul_zero]

theorem threshold (w : Dist A) (P : A → Prop) {f : A → ℝ} {c : ℝ}
    (hc : 0 < c) (hn : ∀ x, 0 ≤ f x) (h : ∀ x, P x → c ≤ f x) :
    w.mass P ≤ w.avg f / c := by
  rw [le_div_iff₀ hc,mul_comm,← scale]
  exact w.mono fun x => by split <;> [exact h _ ‹_›;exact hn x]

def times (w : Dist A) (v : Dist B) : Dist (A × B) where
  p x := w.p x.1 * v.p x.2
  nn x := mul_nonneg (w.nn _) (v.nn _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,Dist.total]

theorem times_avg (w : Dist A) (v : Dist B) (f : A × B → ℝ) :
    (w.times v).avg f = w.avg (fun a => v.avg (fun b => f (a,b))) := by
  simp only [avg,times,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem times_mass (w : Dist A) (v : Dist B) (P : A × B → Prop) :
    (w.times v).mass P = w.avg (fun a => v.mass (fun b => P (a,b))) := by
  rw [mass,times_avg];rfl

theorem rectangle (w : Dist A) (v : Dist B) (P : A → Prop) (Q : B → Prop) :
    (w.times v).mass (fun x => P x.1 ∧ Q x.2) = w.mass P * v.mass Q := by
  rw [times_mass,mul_comm,← scale]
  refine w.congr fun x => ?_
  by_cases h : P x <;> simp [h,mass]

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem replace_axis (i : I) (q : Dist (V i)) (f : Point V → ℝ) :
    (tensor (update w i q)).avg f =
      q.avg (fun a => (tensor w).avg (fun x => f (update x i a))) := by
  let flip : V i × Point V → V i × Point V := fun t => (t.2 i,update t.2 i t.1)
  have inv : Involutive flip := by rintro ⟨a,x⟩;simp [flip]
  have aux (z : Point V) : (tensor w).p z =
      (w i).p (z i) * ∏ j ∈ univ.erase i, (w j).p (z j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have aux' (z : Point V) : (tensor (update w i q)).p z =
      q.p (z i) * ∏ j ∈ univ.erase i, (w j).p (z j) := by
    change (∏ j, (update w i q j).p (z j)) = _
    rw [← mul_prod_erase _ _ (mem_univ i),update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  calc
    _ = ((w i).times (tensor (update w i q))).avg (fun x => f x.2) := by
      rw [times_avg];exact ((w i).const _).symm
    _ = (q.times (tensor w)).avg (fun x => f (update x.2 i x.1)) := by
      refine Fintype.sum_equiv inv.toPerm _ _ ?_
      rintro ⟨a,x⟩
      change (w i).p a * (tensor (update w i q)).p x * f x =
        q.p (x i) * (tensor w).p (update x i a) * f (update (update x i a) i (x i))
      have e : (∏ j ∈ univ.erase i, (w j).p (update x i a j)) =
          ∏ j ∈ univ.erase i, (w j).p (x j) :=
        prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
      rw [aux',aux,e,update_self,update_idem,update_eq_self];ring
    _ = _ := by rw [times_avg]

theorem reset (i : I) (f : Point V → ℝ) :
    (tensor w).avg f = (w i).avg (fun a => (tensor w).avg (fun x => f (update x i a))) := by
  simpa only [update_eq_self] using replace_axis w i (w i) f

theorem redraw (i : I) (f : Point V → ℝ) :
    (tensor w).avg f = (tensor w).avg (fun x => (w i).avg (fun a => f (update x i a))) :=
  (reset w i f).trans ((w i).swap (tensor w) _)

end Dist
end Ferrers.Stab
