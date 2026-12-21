import EvenKhintchine.FiveDistance
import EvenKhintchine.FourRate
import EvenKhintchine.EntropyFour

/-! Distances to the pair and the four, with any placement of zero slots. -/
noncomputable section
namespace EK.Tie
open Real Finset Cube Transition
variable {n : ℕ} {a b : Fin n → ℝ}

def supported (b : Fin n → ℝ) (c : ℝ) : Prop := ∀ i,b i^2=0 ∨ b i^2=c
def target (b : Fin n → ℝ) : Prop :=
  energy b = 1 ∧ (∀ i,0 ≤ b i) ∧ (supported b (1/2) ∨ supported b (1/4))
def distance (a b : Fin n → ℝ) := ∑ i,(|a i|-b i)^2

theorem nz_fourth {c : ℝ} (ha : energy a=1) (hs : supported a c) : ∑ i,a i^4=c := by
  have h (i) : a i^4=c*a i^2 := by
    rw [show a i^4=(a i^2)^2 by ring]
    rcases hs i with hh|hh <;> rw [hh] <;> ring
  simp only [h,← mul_sum,show ∑ i,a i^2=1 from ha,mul_one]

theorem reindex (e : Equiv.Perm (Fin n)) (h : target b) :
    target (b ∘ e.symm) ∧ distance a (b ∘ e.symm)=distance (a ∘ e) b := by
  refine ⟨⟨(Equiv.sum_comp e.symm (fun i => b i^2)).trans h.1,fun _ => h.2.1 _,?_⟩,?_⟩
  · exact h.2.2.imp (fun h i => h (e.symm i)) (fun h i => h (e.symm i))
  rw [distance,distance,← Equiv.sum_comp e]
  simp

theorem padded_target (j : Fin 5) : target (pad j) := by
  refine ⟨pad_unit (by decide) j,pad_nonneg j,Or.inr (fun i => ?_)⟩
  unfold pad
  split
  · exact Or.inl (by norm_num)
  exact Or.inr (by simp [sq_sqrt])

def topPair : Fin 5 → ℝ := fun i => if i≤1 then 1/√2 else 0

theorem pair_target : target topPair := by
  refine ⟨?_,fun i => by unfold topPair;split <;> positivity,Or.inl (fun i => ?_)⟩
  · change ∑ i,topPair i^2=1
    rw [Five.sum5]
    norm_num [topPair,Fin.le_def,sq_sqrt]
  · unfold topPair
    split
    · exact Or.inr (by simp [sq_sqrt])
    exact Or.inl (by simp)

theorem dist_le (a : Fin n → ℝ) (ha : energy a=1) (h : target b) :
    distance a b ≤ 2 := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    show (|a i|-b i)^2 ≤ a i^2+b i^2 by
      linarith only [sq_abs (a i),mul_nonneg (abs_nonneg (a i)) (h.2.1 i)]
  rw [sum_add_distrib,show ∑ i,a i^2=1 from ha,show ∑ i,b i^2=1 from h.1] at hh
  exact hh.trans_eq (by norm_num)

theorem distance_nn (a b : Fin n → ℝ) : 0 ≤ distance a b := by unfold distance;positivity

theorem zero (h : distance a b=0) (i) : a i^2=b i^2 := by
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (|a j|-b j))).mp h i (mem_univ _)))
  rw [← sq_abs,he]

end EK.Tie
