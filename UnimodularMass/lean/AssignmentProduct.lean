import LevelCapacity
import SlotMarginals
noncomputable section
open Finset Real
namespace Mass.Assignment
open Stable
variable {ι β J : Type} [Fintype ι] [Fintype J]
  {S : J → Finset β} {v : J → β → ι → ℕ} {p : J → β → ℝ} {b : ι → ℕ}

def counts (v : J → β → ι → ℕ) (x : J → β) (i : ι) := ∑ j, v j (x j) i

def averages (S : J → Finset β) (p : J → β → ℝ) (v : J → β → ι → ℕ) (b : ι → ℕ) :=
  ∀ i, ∑ j, ∑ y ∈ S j, (v j y i : ℝ)*p j y = (b i : ℝ)

def everyWeight (S : Finset β) (D : β → ι → ℕ) :=
  ∀ w : β → ℝ, (∀ y ∈ S, 0 < w y) → stable S D w

theorem countTotal {d : J → ℕ} (hp : ∀ j, OnSet (S j) (p j))
    (hav : averages S p v b) (ht : ∀ j, total (S j) (v j) (d j)) :
    ∑ i, b i = ∑ j, d j := by
  suffices e : ((∑ i, b i : ℕ) : ℝ) = ((∑ j, d j : ℕ) : ℝ) by exact_mod_cast e
  unfold averages at hav
  simp only [Nat.cast_sum,← hav]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul,← Nat.cast_sum]
  rw [sum_congr rfl (fun y hy => by rw [ht j y hy] :
    ∀ y ∈ S j, ((∑ i, v j y i : ℕ):ℝ) * p j y = (d j:ℝ)*p j y),
    ← mul_sum,(hp j).norm,mul_one]

variable [DecidableEq J]

theorem assignmentTotal {d : J → ℕ} (hp : ∀ j, OnSet (S j) (p j))
    (hav : averages S p v b) (ht : ∀ j, total (S j) (v j) (d j)) :
    total (Fintype.piFinset S) (counts v) (∑ i, b i) := by
  intro x hx
  rw [countTotal hp hav ht]
  unfold counts
  rw [sum_comm]
  exact sum_congr rfl fun j _ => ht j _ (Fintype.mem_piFinset.mp hx j)

omit [Fintype ι] in
theorem assignmentBound (hd : ∀ j, ∀ y ∈ S j, ∀ i, v j y i ≤ 1)
    (x) (hx : x ∈ Fintype.piFinset S) (i : ι) :
    counts v x i ≤ Fintype.card J := by
  unfold counts
  exact (sum_le_sum (fun j _ => hd j _ (Fintype.mem_piFinset.mp hx j) i)).trans (by simp)

theorem product {K : Type} [CommSemiring K] (S : J → Finset β) (v : J → β → ι → ℕ)
    (w : J → β → K) (z : ι → K) :
    form (Fintype.piFinset S) (counts v) (fun x => ∏ j, w j (x j)) z =
      ∏ j, form (S j) (v j) (w j) z := by
  unfold form
  rw [prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  congr 1
  unfold powers counts
  rw [prod_comm (s := univ) (t := univ) (f := fun j i => z i ^ v j (x j) i)]
  simp_rw [prod_pow_eq_pow_sum]

theorem rewardStable (hs : ∀ j, everyWeight (S j) (v j)) (g : J → β → ℝ) :
    stable (Fintype.piFinset S) (counts v) (reward id g) := by
  intro z hz
  simp only [reward,id_eq,exp_sum,Complex.ofReal_prod]
  rw [product S v (fun j y => (exp (g j y) : ℂ))]
  exact prod_ne_zero_iff.mpr fun j _ => hs j (fun y => exp (g j y)) (fun _ _ => exp_pos _) z hz
end Mass.Assignment
