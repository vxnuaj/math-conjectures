import OrderedRound

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Edits
variable {n : ℕ}

def letter (n : ℕ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else if k = 1 ∨ k = -1 then 1/(2*n) else 0

def weight (x : Vec n) := ∏ i, letter n (x i)

def edits (x : Vec n) : ℝ := ∑ i, if x i = 0 then (0:ℝ) else 1

theorem nonneg (x : Vec n) : 0 ≤ weight x := by
  apply prod_nonneg
  intro i _
  unfold letter; split_ifs <;> positivity

theorem ternary (hn : 0 < n) (x : Vec n) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    0 < weight x ∧ log (weight x) = -edits x * log (2*n) := by
  have pos (i) : 0 < letter n (x i) := by
    have := h i
    unfold letter; split_ifs <;> first | positivity | omega
  refine ⟨prod_pos fun i _ => pos i,?_⟩
  rw [weight,log_prod (fun i _ => (pos i).ne'),edits,neg_mul,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have := h i
  by_cases e : x i = 0
  · simp [e,letter]
  simp [letter,e,show x i = 1 ∨ x i = -1 by omega]
  rw [← _root_.mul_inv_rev,log_inv]

theorem codeBound (hn : 0 < n) (B : Finset (Vec n)) (y : Vec n) :
    ∑ x ∈ B, weight (x-y) ≤ (n:ℝ)+1 := by
  let T (_ : Fin n) := ({0,1,-1} : Finset ℤ)
  let U := Fintype.piFinset T
  let D := B.image (fun x => x-y)
  have zero (x) (h : x ∉ U) : weight x = 0 := by
    have e : ¬ ∀ i, x i ∈ T i := mt Fintype.mem_piFinset.mpr h
    push Not at e
    obtain ⟨i,hi⟩ := e
    simp only [T,mem_insert,mem_singleton,not_or] at hi
    exact prod_eq_zero (mem_univ i) (by simp [letter,hi.1,hi.2.1,hi.2.2])
  have eq : ∑ x ∈ B, weight (x-y) = ∑ x ∈ D, weight x :=
    (sum_image (fun _ _ _ _ h => sub_left_inj.mp h)).symm
  rw [eq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show D ⊆ D ∪ U from subset_union_left)
    (fun x _ _ => nonneg x)) ?_
  rw [← sum_subset (show U ⊆ D ∪ U from subset_union_right) (fun x _ no => zero x no)]
  have t (i) : ∑ a ∈ T i, letter n a = 1+1/(n:ℝ) := by
    simp [T,letter]
    ring
  rw [show ∑ x ∈ U, weight x = ∏ i, ∑ a ∈ T i, letter n a from
    (prod_univ_sum T fun _ a => letter n a).symm]
  simp only [t,prod_const,card_univ,Fintype.card_fin]
  by_cases e : n = 1
  · subst n; norm_num
  have b : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have c := add_one_le_exp (1/(n:ℝ))
  rw [add_comm] at c
  apply le_trans (pow_le_pow_left₀ (by positivity) c n)
  rw [← exp_nat_mul,mul_one_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  linarith [exp_one_lt_d9]

variable {ι : Type}
def marg (B : Finset ι) (p : ι → ℝ) (f : ι → Vec n) (y : Vec n) :=
  ∑ x ∈ B.filter (fun x => f x = y), p x

theorem expect (B : Finset ι) (p : ι → ℝ) (f : ι → Vec n) (g : Vec n → ℝ) :
    ∑ y ∈ B.image f, marg B p f y * g y = ∑ x ∈ B, p x * g (f x) := by
  rw [← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
    (fun x hx => mem_image_of_mem _ hx) (fun x => p x * g (f x))]
  apply sum_congr rfl
  intro y _
  rw [marg,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem margPos {B : Finset ι} {p : ι → ℝ} (h : ∀ i ∈ B, 0 < p i)
    (f : ι → Vec n) {y : Vec n} (hy : y ∈ B.image f) : 0 < marg B p f y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact sum_pos (fun _ ht => h _ (mem_filter.mp ht).1) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

/-- No conditional independence between the original and repaired outcomes is needed. -/
theorem sparseEntropy (hn : 0 < n) (B : Finset ι) (p : ι → ℝ)
    (pos : ∀ i ∈ B, 0 < p i) (tot : ∑ i ∈ B, p i = 1)
    (s r : ι → Vec n) (near : ∀ x ∈ B, ∀ i, -1 ≤ (s x - r x) i ∧ (s x - r x) i ≤ 1) :
    Hfin (B.image s) (marg B p s) ≤ Hfin (B.image r) (marg B p r) +
      log (n+1:ℝ) + (∑ x ∈ B, p x * edits (s x-r x)) * log (2*n) := by
  let S := B.image s
  let R := B.image r
  let P := marg B p s
  let Q := marg B p r
  let g (y) := ∑ z ∈ R, Q z * weight (y-z)
  have norm (f : ι → Vec n) : ∑ y ∈ B.image f, marg B p f y = 1 := by
    simpa only [mul_one,tot] using expect B p f (fun _ => 1)
  have bound : ∑ y ∈ S, g y ≤ (n:ℝ)+1 := by
    unfold g
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun z => Q z * ((n:ℝ)+1)) (fun z hz => ?_)) ?_
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (codeBound hn S z) (margPos pos r hz).le
    rw [← sum_mul,show ∑ z ∈ R, Q z = 1 from norm r,one_mul]
  have le (x) (hx : x ∈ B) : Q (r x)*weight (s x-r x) ≤ g (s x) :=
    single_le_sum (f := fun z => Q z * weight (s x-z))
      (fun z hz => mul_nonneg (margPos pos r hz).le (nonneg _)) (mem_image_of_mem r hx)
  have qp (x) (hx : x ∈ B) : 0 < Q (r x) := margPos pos r (mem_image_of_mem _ hx)
  have gp (y) (hy : y ∈ S) : 0 < g y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mul_pos (qp x hx) (ternary hn _ (near x hx)).1).trans_le (le _ hx)
  have cb := cost S P g _ (fun _ hy => margPos pos s hy) gp (by positivity) (norm s) bound
  have eq (y) (hy : y ∈ S) : P y * log (P y / g y) =
      -(-P y * log (P y)) - P y * log (g y) := by
    rw [log_div (margPos pos s hy).ne' (gp y hy).ne']; ring
  rw [sum_congr rfl eq,sum_sub_distrib,sum_neg_distrib] at cb
  have t : ∑ y ∈ S, P y * log (g y) = ∑ x ∈ B, p x * log (g (s x)) :=
    expect B p s (fun y => log (g y))
  rw [t] at cb
  have h : ∑ x ∈ B, (p x * log (Q (r x)) - p x * edits (s x-r x)*log (2*n)) ≤
      ∑ x ∈ B, p x * log (g (s x)) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨wp,we⟩ := ternary hn _ (near x hx)
    have a := log_le_log (mul_pos (qp x hx) wp) (le _ hx)
    rw [log_mul (qp x hx).ne' wp.ne',we] at a
    linarith [mul_le_mul_of_nonneg_left a (pos x hx).le]
  rw [sum_sub_distrib,← sum_mul (f := fun x => p x * edits (s x-r x)),
      ← expect B p r (fun y => log (Q y))] at h
  change Hfin S P ≤ Hfin R Q + _ + _
  rw [Hfin,Hfin]
  simp only [neg_mul,sum_neg_distrib] at cb ⊢
  linarith
end Mass.Edits
