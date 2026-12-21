module
public import PlanarCover.Walk
@[expose] public section
namespace Cover
open Finset Sum

/-! Each link in E contributes a fresh degree-two vertex between its
two hubs. Several links may have the same endpoints. -/
namespace Links
variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
variable (a b : E → A)

def nb : A ⊕ E → Finset (A ⊕ E)
  | inl x => (univ.filter fun e => a e = x ∨ b e = x).image inr
  | inr e => {inl (a e), inl (b e)}

omit [Fintype A] in
lemma symm (x y : A ⊕ E) : y ∈ nb a b x ↔ x ∈ nb a b y := by
  cases x <;> cases y <;> simp [nb, eq_comm]

omit [Fintype A] in
lemma loopless (x : A ⊕ E) : x ∉ nb a b x := by
  cases x <;> simp [nb]

omit [Fintype A] in
lemma degree (x : A) :
    (nb a b (inl x)).card = (univ.filter fun e => a e = x ∨ b e = x).card :=
  card_image_of_injective _ inr_injective

lemma sum_inc (ne : ∀ e, a e ≠ b e) (f : (A ⊕ E) → (A ⊕ E) → ℚ) :
    ∑ x, ∑ y ∈ nb a b x, f x y =
    ∑ e, (f (inl (a e)) (inr e) + f (inl (b e)) (inr e) +
          (f (inr e) (inl (a e)) + f (inr e) (inl (b e)))) := by
  rw [Fintype.sum_sum_type, sum_add_distrib]
  congr 1
  · simp only [nb, sum_image (inr_injective.injOn), sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have h (x : A) :
        (if a e = x ∨ b e = x then f (inl x) (inr e) else 0) =
        (if a e = x then f (inl x) (inr e) else 0) +
        (if b e = x then f (inl x) (inr e) else 0) := by
      by_cases ha : a e = x
      · subst x; simp [(ne e).symm]
      · simp [ha]
    simp only [h, sum_add_distrib]
    simp
  · refine sum_congr rfl fun e _ => ?_
    simp [nb, ne e]

lemma vol (ne : ∀ e, a e ≠ b e) :
    volume (nb a b) = 4 * (Fintype.card E : ℚ) := by
  have h := sum_inc a b ne (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  unfold volume
  rw [h]
  ring

lemma dirichlet (ne : ∀ e, a e ≠ b e) (f : A ⊕ E → ℚ) :
    energy (nb a b) f =
    ∑ e, ((f (inl (a e)) - f (inr e))^2 + (f (inl (b e)) - f (inr e))^2) := by
  have h := sum_inc a b ne (fun x y => f x * (f x - f y))
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  unfold energy
  rw [h]
  exact sum_congr rfl fun e _ => by ring
end Links
