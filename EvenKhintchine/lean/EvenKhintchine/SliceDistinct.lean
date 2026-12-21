import EvenKhintchine.SlicePowers

/-! Ordered sums over distinct indices. Repeated arguments are subtracted
only inside a sum where the preceding indices are distinct. -/
noncomputable section
namespace EK.Slice
open Finset Real
variable {n : ℕ}

def z1 (f : Fin n → ℝ) := ∑ i, f i
def z2 (f : Fin n → Fin n → ℝ) := z1 (fun i => z1 (f i)-f i i)
def z3 (f : Fin n → Fin n → Fin n → ℝ) :=
  z2 (fun i j => z1 (f i j)-f i j i-f i j j)
def z4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :=
  z3 (fun i j k => z1 (f i j k)-f i j k i-f i j k j-f i j k k)

theorem z1_nn (f : Fin n → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ z1 f :=
  sum_nonneg (fun i _ => h i)

theorem z2_nn (f : Fin n → Fin n → ℝ) (h : ∀ i j, i ≠ j → 0 ≤ f i j) : 0 ≤ z2 f := by
  apply z1_nn
  intro i
  apply sub_nonneg.mpr
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({i} : Finset (Fin n)))
    (f:=f i) (fun j _ hj => h _ _ (Ne.symm (by simpa using hj)))
  simpa [z1] using hs

theorem z3_nn (f : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 ≤ f i j k) : 0 ≤ z3 f := by
  apply z2_nn
  intro i j hij
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin n)))
    (f:=f i j) (fun k _ hk => by
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact h _ _ _ hij (Ne.symm hk.1) (Ne.symm hk.2))
  simp only [sum_insert (by simpa using hij : i ∉ ({j} : Finset (Fin n))),sum_singleton] at hs
  unfold z1
  linarith only [hs]

theorem z4_nn (f : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l → 0 ≤ f i j k l) :
    0 ≤ z4 f := by
  apply z3_nn
  intro i j k hij hik hjk
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j,k} : Finset (Fin n)))
    (f:=f i j k) (fun l _ hl => by
      simp only [mem_insert,mem_singleton,not_or] at hl
      exact h _ _ _ _ hij hik hjk (Ne.symm hl.1) (Ne.symm hl.2.1) (Ne.symm hl.2.2))
  simp [sum_insert,hij,hik,hjk] at hs
  unfold z1
  linarith only [hs]

theorem Normal.radius {w : Fin n → ℝ} (hw : Normal w) (i : Fin n) :
    -1 ≤ w i ∧ w i ≤ 1 := by
  have h := single_le_sum (s:=univ) (f:=fun i => w i^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  have h0 : ∑ j, w j^2=1 := hw.2
  rw [h0] at h
  constructor <;> nlinarith

end EK.Slice
