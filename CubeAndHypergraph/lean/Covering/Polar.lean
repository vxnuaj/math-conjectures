import Covering.Cube
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Split binary quadratic spaces. A full singular affine flat has 2^d points
in dimension 2d. The symmetries used for averaging are affine involutions. -/
noncomputable section
open Finset
namespace Polar

abbrev F := ZMod 2
abbrev Plane := F × F
abbrev V (d : ℕ) := Fin d → Plane

variable {d : ℕ}

theorem casesF (x : F) : x = 0 ∨ x = 1 := (by decide +kernel : ∀ x : F, x = 0 ∨ x = 1) x

lemma double (x : F) : x+x = 0 := (by decide +kernel : ∀ x : F, x+x = 0) x

lemma twice (x : V d) : x+x = 0 := by
  funext i
  exact Prod.ext (double _) (double _)

lemma undo (x y : V d) : x+y+y = x := by rw [add_assoc,twice,add_zero]

def q (v : V d) : F := ∑ i, (v i).1 * (v i).2
def B (u v : V d) : F := ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1)
def points (d : ℕ) := (univ : Finset (V d)).filter (fun v => q v = 0)

@[simp] lemma point {v : V d} : v ∈ points d ↔ q v = 0 := by simp [points]
@[simp] lemma q_zero : q (0 : V d) = 0 := by simp [q]
@[simp] lemma in_points : (0 : V d) ∈ points d := point.mpr q_zero

theorem q_add (x y : V d) : q (x+y) = q x + q y + B x y := by
  simp only [q,B,Pi.add_apply,Prod.fst_add,Prod.snd_add,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem swap_B (x y : V d) : B x y = B y x := by
  unfold B
  exact sum_congr rfl fun _ _ => by ring

theorem B_add (x y z : V d) : B (x+y) z = B x z + B y z := by
  simp only [B,Pi.add_apply,Prod.fst_add,Prod.snd_add,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem B_self (x : V d) : B x x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [mul_comm (x i).2,double]

def Closed (A : Finset (V d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y+z ∈ A

structure Flat (A : Finset (V d)) : Prop where
  card : A.card = 2^d
  singular : A ⊆ points d
  close : Closed A

def flip (h x : V d) := if q h = B x h then x+h else x

lemma flip_sq (h : V d) : Function.Involutive (flip h) := by
  intro x
  by_cases hx : q h = B x h
  · simp [flip,hx,B_add,B_self,undo]
  simp [flip,hx]

lemma flip_q (h x : V d) : q (flip h x) = q x := by
  unfold flip
  split
  next he => rw [q_add,he,add_assoc,double,add_zero]
  rfl

lemma flip_move {x y : V d} (hx : x ∈ points d) (hy : y ∈ points d) : flip (x+y) x = y := by
  have h : q (x+y) = B x (x+y) := by
    rw [q_add,point.mp hx,point.mp hy,swap_B x (x+y),B_add,B_self,swap_B y x,zero_add,zero_add]
  rw [flip,if_pos h,← add_assoc,twice,zero_add]

lemma flip_three (h x y z : V d) :
    flip h (x+y+z) = flip h x + flip h y + flip h z := by
  have sign : ∀ a b c e : F, (if a = b+c+e then (1:F) else 0) =
      (if a = b then 1 else 0)+(if a = c then 1 else 0)+(if a = e then 1 else 0) :=
    by decide +kernel
  have form (x : V d) (i : Fin d) : flip h x i =
      x i + ((if q h = B x h then (1:F) else 0)*(h i).1,
             (if q h = B x h then (1:F) else 0)*(h i).2) := by
    by_cases h1 : q h = B x h <;> simp [flip,h1]
  funext i
  simp only [Pi.add_apply,form,B_add,sign]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

lemma Flat.flip_image {A : Finset (V d)} (ha : Flat A) (h : V d) :
    Flat (A.image (flip h)) := by
  refine ⟨(card_image_of_injective _ (flip_sq h).injective).trans ha.card,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact point.mpr ((flip_q ..).trans (point.mp (ha.singular hx)))
  intro x hx y hy z hz
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,ha.close _ ha' _ hb _ hc,flip_three ..⟩

end Polar
