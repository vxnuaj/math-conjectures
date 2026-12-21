import Mathlib.Analysis.Complex.Polynomial.GaussLucas
noncomputable section
open Finset Polynomial
open scoped Polynomial
namespace Mass.Stable

variable {ι α : Type} [Fintype ι] {K : Type} [CommSemiring K]

def powers (d : ι → ℕ) (z : ι → K) : K := ∏ i, z i ^ d i

def form (S : Finset α) (D : α → ι → ℕ) (w : α → K) (z : ι → K) : K :=
  ∑ x ∈ S, w x * powers (D x) z

def upper (z : ι → ℂ) := ∀ i, 0 < (z i).im

def stable (S : Finset α) (D : α → ι → ℕ) (w : α → ℝ) : Prop :=
  ∀ z : ι → ℂ, upper z → form S D (fun x => (w x : ℂ)) z ≠ 0

def total (S : Finset α) (D : α → ι → ℕ) (h : ℕ) : Prop :=
  ∀ x ∈ S, ∑ i, D x i = h

def level (S : Finset α) (D : α → ι → ℕ) (j : ι) (k : ℕ) :=
  S.filter fun x => D x j = k

variable {S : Finset α} {D : α → ι → ℕ} {w : α → K} {z : ι → K} {h : ℕ}

theorem formHomog (ht : total S D h) (w : α → K) (z : ι → K) (a : K) :
    form S D w (fun i => a*z i) = a^h * form S D w z := by
  rw [form,form,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [powers,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ht x hx,mul_left_comm]

theorem formPos {w : α → ℝ} {z : ι → ℝ} (ne : S.Nonempty) (hw : ∀ x ∈ S, 0 < w x)
    (hz : ∀ i, 0 < z i) (D : α → ι → ℕ) : 0 < form S D w z := by
  exact sum_pos (fun x hx => mul_pos (hw x hx) (prod_pos fun i _ => pow_pos (hz i) _)) ne

omit [Fintype ι] in
theorem upperNe {v : ι → ℂ} (hv : upper v) (i : ι) : v i ≠ 0 := by
  intro e
  have p := hv i
  rw [e,Complex.zero_im] at p
  exact lt_irrefl _ p

variable [DecidableEq ι]

def rest (d : ι → ℕ) (j : ι) (z : ι → K) := ∏ i ∈ univ.erase j, z i ^ d i

def uni (S : Finset α) (D : α → ι → ℕ) (w : α → K) (z : ι → K) (j : ι) : K[X] :=
  ∑ x ∈ S, C (w x * rest (D x) j z) * X ^ D x j

theorem powersSplit (d : ι → ℕ) (j : ι) (z : ι → K) :
    powers d z = rest d j z * z j ^ d j :=
  (prod_erase_mul _ _ (mem_univ j)).symm

theorem powersUpdate (d : ι → ℕ) (j : ι) (z : ι → K) (a : K) :
    powers d (Function.update z j a) = rest d j z * a ^ d j := by
  rw [powersSplit d j,Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem evalUni (S : Finset α) (D : α → ι → ℕ) (w : α → K) (z : ι → K) (j : ι) (a : K) :
    (uni S D w z j).eval a = form S D w (Function.update z j a) := by
  simp only [uni,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,form,powersUpdate,mul_assoc]

theorem degreeUni {N : ℕ} (hd : ∀ x ∈ S, ∀ i, D x i ≤ N) (w : α → K) (z : ι → K) (j : ι) :
    (uni S D w z j).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (hd x hx j))

theorem coeffUni (S : Finset α) (D : α → ι → ℕ) (w : α → K) (z : ι → K) (j : ι) (k : ℕ) :
    (uni S D w z j).coeff k * z j ^ k = form (level S D j k) D w z := by
  rw [uni,finsetSum_coeff,form,level,sum_mul,Finset.sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [coeff_C_mul_X_pow,powersSplit _ j]
  by_cases e : D x j = k
  · simp [e,mul_assoc]
  · simp [e,Ne.symm e]
end Mass.Stable
