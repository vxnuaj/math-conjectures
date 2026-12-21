import BlockCuts
noncomputable section
open Finset Real
namespace Mass.Block
open Info
variable {α β γ ι κ : Type} [DecidableEq β] [DecidableEq γ]
  {B : Finset α} {p : α → ℝ} {T : Finset ι} {u : ι → ℝ} {v : ι → α → ℝ}

def point (y z : β) := if y = z then (1:ℝ) else 0

theorem pointLaw {A : Finset β} {y : β} (hy : y ∈ A) : OnSet A (point y) := by
  refine ⟨fun z => by unfold point; split <;> norm_num,fun z hz => ?_,?_⟩
  · exact if_neg fun e : y = z => hz (e ▸ hy)
  · simp [point,hy]

theorem pointEntropy (A : Finset β) (y : β) : Hfin A (point y) = 0 := by
  apply sum_eq_zero
  intro z _
  unfold point
  split <;> simp

theorem constantPush (hp : OnSet B p) (f : α → β) (y : β)
    (h : ∀ x, p x ≠ 0 → f x = y) : push B p f = point y := by
  funext z
  rw [push,sum_filter,point]
  split
  next e =>
    rw [← hp.norm]
    refine sum_congr rfl fun x _ => ?_
    by_cases n : p x = 0
    · simp [n]
    exact if_pos ((h x n).trans e)
  next e =>
    apply sum_eq_zero
    intro x _
    by_cases n : p x = 0
    · simp [n]
    exact if_neg fun a => e ((h x n).symm.trans a)

theorem mixPoint (T : Finset ι) (u : ι → ℝ) (f : ι → β) :
    mix T u (fun t => point (f t)) = push T u f := by
  funext z
  simp [mix,push,point,sum_filter]

theorem mixSame {w : α → ℝ} (hu : OnSet T u) (h : ∀ t ∈ T, v t = w) :
    mix T u v = w := by
  funext z
  rw [mix,sum_congr rfl (fun t ht => by rw [h t ht] : ∀ t ∈ T, u t * v t z = u t * w z),
    ← sum_mul,hu.norm,one_mul]

theorem mixSwap {S : Finset κ} (w : κ → ℝ) (a : ι → κ → α → ℝ) :
    mix T u (fun t => mix S w (a t)) = mix S w (fun s => mix T u fun t => a t s) := by
  funext z
  simp only [mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem projectionGain (hu : OnSet T u) (hv : ∀ t ∈ T, OnSet B (v t))
    (Y : α → β) (F : β → γ) :
    H B (mix T u v) (F ∘ Y) - ∑ t ∈ T, u t * H B (v t) (F ∘ Y) ≤
    H B (mix T u v) Y - ∑ t ∈ T, u t * H B (v t) Y := by
  have e (q) : H B q (F ∘ Y) = H (B.image Y) (push B q Y) F :=
    entSame (pushComp _ _ _ _).symm
  simp_rw [e]
  simpa only [H,mix_push] using gain hu (fun t ht => pushLaw (hv t ht) Y) F

theorem deterministicGain (hu : OnSet T u) (hv : ∀ t ∈ T, OnSet B (v t))
    (F : α → β) (g : ι → β)
    (h : ∀ t ∈ T, ∀ x, v t x ≠ 0 → F x = g t) :
    H T u g ≤ Hfin B (mix T u v) - ∑ t ∈ T, u t * Hfin B (v t) := by
  have eq (t) (ht : t ∈ T) : push B (v t) F = point (g t) :=
    constantPush (hv t ht) F _ (h t ht)
  have m : push B (mix T u v) F = push T u g := by
    rw [mix_push,← mixPoint]
    funext y
    exact sum_congr rfl fun t ht => by dsimp only; rw [eq _ ht]
  have e (t) (ht : t ∈ T) : u t * H B (v t) F = 0 := by
    rw [H,eq _ ht,pointEntropy,mul_zero]
  have a := gain hu hv F
  rwa [sum_eq_zero e,sub_zero,entSame m] at a
end Mass.Block
