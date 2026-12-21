import MarginalDual
noncomputable section
open Finset Real
namespace Mass.Assignment
variable {α β J : Type} [Fintype J] {T : Finset α} {S : J → Finset β}
  {p : J → β → ℝ} {f : α → J → β} {g : J → β → ℝ} {q : α → ℝ} {B : ℝ}

def reward (f : α → J → β) (g : J → β → ℝ) (x : α) := exp (∑ j, g j (f x j))

theorem attain (h : 0 < ∑ x ∈ T, reward f g x) :
    ∃ q ∈ laws T, Hfin T q + value T f q g = log (∑ x ∈ T, reward f g x) := by
  classical
  let Z := ∑ x ∈ T, reward f g x
  let q (x) := if x ∈ T then reward f g x / Z else 0
  have good (x) (hx : x ∈ T) : q x = reward f g x / Z := if_pos hx
  have s : ∑ x ∈ T, q x = 1 := by
    rw [sum_congr rfl good,← sum_div]
    exact div_self h.ne'
  refine ⟨q,⟨fun x => ?_,fun x hx => if_neg hx,s⟩,?_⟩
  · unfold q; split
    · exact div_nonneg (exp_pos _).le h.le
    exact le_rfl
  have e (x) (hx : x ∈ T) :
      -q x * log (q x) + (∑ j, g j (f x j)) * q x = log Z * q x := by
    rw [good x hx,reward,log_div (exp_pos _).ne' h.ne',log_exp]
    ring
  rw [Hfin,value,← sum_add_distrib,sum_congr rfl e,← mul_sum,s,mul_one]

variable [DecidableEq β]

theorem marginals (hp : ∀ j, OnSet (S j) (p j))
    (h : ∀ g, loss T f S p q g ≤ -B) :
    (∀ j, Info.push T q (fun x => f x j) = p j) ∧ B ≤ Hfin T q := by
  classical
  constructor
  · intro i
    funext y
    let R := Info.push T q (fun x => f x i) y
    change R = p i y
    by_contra ne
    let t := (Hfin T q - B + 1)/(p i y - R)
    let g := fun (j : J) (b : β) => if j = i then (if b = y then t else 0) else 0
    have v : value T f q g = t*R := by
      unfold value
      simp only [g,sum_ite_eq',mem_univ,if_true,ite_mul,zero_mul,R,Info.push,mul_sum,sum_filter,mul_ite,mul_zero]
    have m : target S p g = t*p i y := by
      unfold target
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · by_cases hy : y ∈ S i
        · simp [g,ite_mul,hy]
        · simp [g,ite_mul,hy,(hp i).off y hy]
      intro j _ e
      simp [g,e]
    have e : t*(p i y - R) = Hfin T q - B + 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ne))
    have a := h g
    rw [loss,v,m] at a
    linarith
  · have a := h 0
    simp [loss,target,value] at a
    linarith

theorem realize (hp : ∀ j, OnSet (S j) (p j))
    (h : ∀ g, 0 < ∑ x ∈ T, reward f g x ∧
      B + target S p g ≤ log (∑ x ∈ T, reward f g x)) :
    ∃ q, OnSet T q ∧ (∀ j, Info.push T q (fun x => f x j) = p j) ∧ B ≤ Hfin T q := by
  have v (g) : ∃ q ∈ laws T, loss T f S p q g ≤ -B := by
    obtain ⟨q,hq,e⟩ := attain (h g).1
    exact ⟨q,hq,by unfold loss; linarith only [e,(h g).2]⟩
  obtain ⟨q,hq,m⟩ := dual v
  exact ⟨q,hq,marginals hp m⟩
end Mass.Assignment
