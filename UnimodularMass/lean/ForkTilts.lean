import ForkQuotas

/-! Individual rewards factor through positive rescaling of leaf variables.
Identification by label preserves the upper half-plane property. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}

open Stable
variable {R : Type} [CommSemiring R]

def bern (z : I → ℝ) (i : I) (k : ℤ) : ℝ :=
  if k = 0 then 1-frac (z i) else if k = 1 then frac (z i) else 0

omit [DecidableEq I] [Fintype I] in
theorem bernLaw (z : I → ℝ) (i : I) : OnSet two (bern z i) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    unfold bern
    split
    · exact sub_nonneg.mpr (Int.fract_lt_one (z i)).le
    split
    · exact Int.fract_nonneg _
    exact le_rfl
  · intro k hk
    simp only [binary,not_or] at hk
    simp [bern,hk.1,hk.2]
  simp [two,bern]

def gain (g : I → ℤ → ℝ) (i : I) := g i 1 - g i 0

def base (g : I → ℤ → ℝ) := ∑ i, g i 0

omit [DecidableEq I] in
theorem expGain (g : I → ℤ → ℝ) (z : I → ℝ) :
    Assignment.target (fun _ => two) (bern z) g =
      base g + ∑ i, frac (z i) * gain g i := by
  rw [Assignment.target,base,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [two,bern,gain]
  ring

theorem reward (g : I → ℤ → ℝ) (X : Finset I) :
    Assignment.reward bit g X = exp (base g) * ∏ i ∈ X, exp (gain g i) := by
  have e (i) : g i (bit X i) = g i 0 + if i ∈ X then gain g i else 0 := by
    by_cases h : i ∈ X <;> simp [bit,h,gain]
  simp only [Assignment.reward,e,sum_add_distrib,sum_ite_mem,univ_inter,exp_add,base]
  rw [exp_sum X]

omit [DecidableEq I] [Fintype I] in
theorem powersDegree (tag : I → κ) (X : Finset I) (x : κ → R) :
    powers (degree tag X) x = ∏ i ∈ X, x (tag i) := by
  rw [powers,← prod_fiberwise X tag (fun i => x (tag i))]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr rfl (g := fun _ => x j) (fun i hi => congrArg x (mem_filter.mp hi).2),prod_const]
  rfl

theorem formEval (φ : ℝ →+* R) (tag : I → κ) (z : I → ℝ)
    (g : I → ℤ → ℝ) (x : κ → R) (F : Finset (Fork I)) :
    form (paths z univ F 0) (degree tag) (fun X => φ (Assignment.reward bit g X)) x =
      φ (exp (base g)) * eval z univ F (fun i => φ (exp (gain g i)) * x (tag i)) 0 := by
  rw [form,eval,mul_sum]
  exact sum_congr rfl fun X _ => by rw [reward,map_mul,map_prod,powersDegree,prod_mul_distrib,mul_assoc]

theorem rewardStable (t : Tree univ F) (z : I → ℝ) (tag : I → κ) (g : I → ℤ → ℝ) :
    stable (paths z univ F 0) (degree tag) (Assignment.reward bit g) := by
  intro x hx
  erw [formEval Complex.ofRealHom tag z g x F]
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  apply (nonvanish (upperRatio t z ?_)).1
  intro i
  simp only [Complex.ofRealHom_eq_coe,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero]
  exact mul_pos (exp_pos _) (hx _)

end Mass.Hierarchy
