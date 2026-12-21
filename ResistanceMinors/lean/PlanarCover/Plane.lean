module
public import PlanarCover.Estimate
@[expose] public section
namespace Cover
open Finset Sum

/- Connectivity by the absence of a separating two-colouring. -/
variable {W : Type}
def Joined (G : W → Finset W) (S : W → Prop) : Prop :=
  ∀ c : W → Bool, (∀ x y, S x → S y → y ∈ G x → c x = c y) →
    ∀ x y, S x → S y → c x = c y

def Model {I : Type} (G : W → Finset W) (H : I → I → Prop) : Prop :=
  ∃ S : I → W → Prop,
    (∀ i, ∃ x, S i x) ∧
    (∀ i, Joined G (S i)) ∧
    (∀ i j x, S i x → S j x → i = j) ∧
    (∀ i j, H i j → ∃ x y, S i x ∧ S j y ∧ y ∈ G x)

namespace Heap
variable {b k : ℕ}

lemma pow_bound (m : ℕ) : m < 2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

lemma connected (hk : 0 < k) : Joined (N b k) (fun _ => True) := by
  intro c he x y _ _
  let f : V b k → ℚ := fun v => if c v then 1 else 0
  have ez : energy (N b k) f = 0 := by
    unfold energy
    refine sum_eq_zero fun z _ => ?_
    have e : ∑ w ∈ N b k z, f w = ∑ _w ∈ N b k z, f z :=
      sum_congr rfl fun w hw => by unfold f; rw [he z w trivial trivial hw]
    rw [e, sum_const, nsmul_eq_mul, sub_self, mul_zero]
  have h := pow_bound b
  have e := oscillation f hk _ h x y
  rw [ez, mul_zero] at e
  unfold f at e
  cases hx : c x <;> cases hy : c y <;> norm_num [hx,hy] at *

end Heap
end Cover
