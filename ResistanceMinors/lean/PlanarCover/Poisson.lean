module
public import PlanarCover.EdgeList
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Finite Poisson problems for simple random walk. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

omit [DecidableEq V] [Fintype V] in
lemma propagate (sc : SimpleConnected G) {P : V → Prop} {x : V} (start : P x)
    (step : ∀ u v, v ∈ G u → P u → P v) (y : V) : P y := by
  classical
  have e := sc.2.2 (fun a => decide (P a)) (fun a b _ _ h =>
    decide_eq_decide.mpr ⟨step a b h,step b a ((sc.2.1 _ _).mp h)⟩) x y trivial trivial
  exact of_decide_eq_true (e ▸ decide_eq_true start)

omit [DecidableEq V] in
lemma neighbors (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V) :
    (G x).Nonempty := by
  obtain ⟨y,ne⟩ := Fintype.exists_ne_of_one_lt_card n x
  by_contra! bad
  exact ne (propagate sc (P := fun z => z=x) rfl (by
    rintro i j e rfl
    simp_all) y)

omit [DecidableEq V] in
lemma min_lap (sc : SimpleConnected G) {f : V → ℝ} {v : V} (base : 0 ≤ f v)
    (bound : ∀ z, f z < 0 → 0 ≤ lap G f z) (x : V) : 0 ≤ f x := by
  obtain ⟨u,_,m⟩ := exists_min_image univ f ⟨x,mem_univ _⟩
  by_contra! l
  have p : f u < 0 := lt_of_le_of_lt (m x (mem_univ _)) l
  have h (i j) (e : j ∈ G i) (eq : f i = f u) : f j = f u := by
    apply (m j (mem_univ _)).antisymm'
    by_contra! t
    have small := sum_lt_sum (s := G i) (f := fun _ => f u) (g := f)
      (fun a _ => m a (mem_univ _)) ⟨j,e,t⟩
    rw [sum_const,nsmul_eq_mul] at small
    have b := bound i (eq ▸ p)
    rw [lap,eq] at b
    linarith only [b,small]
  have c := propagate sc (P := fun z => f z = f u) rfl h v
  linarith only [base,c,p]

omit [DecidableEq V] [Fintype V] in
lemma lap_sub (f g : V → ℝ) (x : V) :
    lap G (f-g) x = lap G f x - lap G g x := by
  simp only [lap,Pi.sub_apply,sum_sub_distrib,mul_sub]
  ring

omit [DecidableEq V] in
lemma lap_sum (sc : SimpleConnected G) (f : V → ℝ) : ∑ x, lap G f x = 0 := by
  have h := pairing G sc.2.1 (fun _ => 1) f
  simp at h
  linarith

omit [DecidableEq V] in
lemma lap_sym (sc : SimpleConnected G) (f g : V → ℝ) :
    ∑ x, f x * lap G g x = ∑ x, g x * lap G f x := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← pairing G sc.2.1,← pairing G sc.2.1]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def pinned (G : V → Finset V) (v : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := lap G f x + if x = v then f v else 0
  map_add' f g := by
    funext x
    simp only [lap,Pi.add_apply,sum_add_distrib,mul_add]
    split <;> ring
  map_smul' a f := by
    funext x
    simp only [lap,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    split <;> ring

lemma pin_total (sc : SimpleConnected G) (v : V) (f : V → ℝ) :
    ∑ x, pinned G v f x = f v := by
  simp [pinned,sum_add_distrib,lap_sum sc]

lemma inj (sc : SimpleConnected G) (v : V) : Function.Injective (pinned G v) := by
  have l (f g : V → ℝ) (h : pinned G v f = pinned G v g) (x : V) : g x ≤ f x := by
    have a : f v = g v := by rw [← pin_total sc v f, h, pin_total sc v]
    apply sub_nonneg.mp
    change 0 ≤ (f-g) x
    apply min_lap sc (v := v) (by simp [a])
    intro z _
    have e := congrFun h z
    simp [pinned,a] at e
    rw [lap_sub,e,sub_self]
  intro f g h
  funext x
  exact (l g f h.symm x).antisymm (l f g h x)

def source (G : V → Finset V) (v x : V) : ℝ :=
  ((G x).card : ℝ) - if x = v then vol G else 0

def H (G : V → Finset V) (v : V) : V → ℝ := by
  classical
  exact if sc : SimpleConnected G then
    (LinearMap.surjective_of_injective (inj sc v) (source G v)).choose
    else 0

lemma pin_H (sc : SimpleConnected G) (v : V) :
    pinned G v (H G v) = source G v := by
  rw [H,dif_pos sc]
  exact (LinearMap.surjective_of_injective (inj sc v) (source G v)).choose_spec

lemma H_zero (sc : SimpleConnected G) (v : V) : H G v v = 0 := by
  rw [← pin_total sc v (H G v),pin_H sc]
  simp [source,sum_sub_distrib,vol]

lemma poisson (sc : SimpleConnected G) (v x : V) :
    lap G (H G v) x = source G v x := by
  have h := congrFun (pin_H sc v) x
  simpa [pinned,H_zero sc] using h

lemma off (sc : SimpleConnected G) {v x : V} (h : x ≠ v) :
    lap G (H G v) x = (G x).card := by simp [poisson sc,source,h]

lemma H_nn (sc : SimpleConnected G) (v x : V) : 0 ≤ H G v x :=
  min_lap sc (H_zero sc v).ge (fun z l => by
    have t : z ≠ v := by rintro rfl; rw [H_zero sc] at l; exact l.false
    rw [off sc t]
    exact Nat.cast_nonneg _) x

end Cover.Law
