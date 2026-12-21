import AssignmentCapacity
import SiteExtension
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Tables.Binary
open Stable Assignment
variable {h : ℕ}

abbrev Word (h : ℕ) := Fin h → Bool

def e (x : Word h) (i : Fin h) : ℕ := (x i).toNat
def size (x : Word h) : ℕ := ∑ i, e x i
def layer (h : ℕ) (t : ℤ) := univ.filter fun x : Word h => (size x:ℤ) = t
def weight {K : Type} [CommMonoid K] (w : Fin h → Bool → K) (x : Word h) :=
  ∏ i, w i (x i)

theorem small (x : Word h) (i : Fin h) : e x i ≤ 1 := by
  unfold e
  cases x i <;> decide

theorem sizeLe (x : Word h) : size x ≤ h := by
  simpa [size] using sum_le_sum (s := univ) (fun i _ => small x i)

def mono (j : Fin h) (a : Bool) : Option (Fin h) → ℕ
  | none => 1 - a.toNat
  | some i => if i = j then a.toNat else 0

theorem degree (x : Word h) (i : Fin h) : counts mono x (some i) = e x i := by
  simp [counts,mono,e]

theorem homogeneous (x : Word h) : ∑ a, counts mono x a = h := by
  unfold counts
  rw [sum_comm]
  have eq (j : Fin h) : ∑ a, mono j (x j) a = 1 := by
    rw [Fintype.sum_option]
    cases x j <;> simp [mono]
  simp [eq]

theorem complement (x : Word h) : counts mono x none + size x = h := by
  simpa only [Fintype.sum_option,degree,size] using homogeneous x

def adjoin {K : Type} [CommSemiring K] (z : Fin h → K) (v : K) : Option (Fin h) → K
  | none => v
  | some i => z i

theorem aug (x : Word h) {K : Type} [CommSemiring K] (z : Fin h → K) (v : K) :
    powers (counts mono x) (adjoin z v) = v ^ counts mono x none * powers (e x) z := by
  simp [powers,Fintype.prod_option,adjoin,degree]

theorem linear {K : Type} [CommSemiring K] (j : Fin h) (w : Bool → K)
    (z : Option (Fin h) → K) :
    form univ (mono j) w z = w false * z none + w true * z (some j) := by
  simp [form,powers,Fintype.prod_option,mono,add_comm]

theorem fullStable {w : Fin h → Bool → ℝ} (hw : ∀ i a, 0 < w i a) :
    stable univ (counts mono) (weight w) := by
  intro z hz
  have eq := product (fun _ : Fin h => (univ : Finset Bool)) mono
    (fun i a => (w i a : ℂ)) z
  rw [Fintype.piFinset_univ] at eq
  simp only [weight,Complex.ofReal_prod]
  rw [eq]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [linear]
  intro bad
  have a := congrArg Complex.im bad
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,Complex.zero_im] at a
  exact (add_pos (mul_pos (hw i false) (hz none)) (mul_pos (hw i true) (hz (some i)))).ne' a

theorem layerStable {w : Fin h → Bool → ℝ} (hw : ∀ i a, 0 < w i a)
    {t : ℤ} (ne : (layer h t).Nonempty) :
    stable (layer h t) e (weight w) := by
  obtain ⟨x,hx⟩ := ne
  have same : layer h t = level univ (counts mono) none (counts mono x none) := by
    ext y
    simp only [layer,level,mem_filter,mem_univ,true_and]
    have et := (mem_filter.mp hx).2
    have a := complement y
    have b := complement x
    omega
  rw [same] at hx
  have s := extract (S := univ) (h := h) (fun y _ => homogeneous y) (fullStable hw)
    (fun y _ => prod_pos fun i _ => hw i (y i)) ⟨x,hx⟩
  rw [← same] at s
  intro z hz bad
  let zz := adjoin z Complex.I
  have u : Stable.upper zz := by
    rintro (_|i)
    · exact show 0 < Complex.I.im by simp
    exact hz i
  apply s zz u
  calc
    _ = Complex.I ^ counts mono x none * form (layer h t) e (fun y => (↑(weight w y):ℂ)) z := by
      rw [form,form,mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [same] at hy
      rw [show zz = adjoin z Complex.I from rfl,aug,(mem_filter.mp hy).2,mul_left_comm]
    _ = 0 := by rw [bad,mul_zero]
end Mass.Tables.Binary
