import LogTangents
noncomputable section
open Finset Real Matrix
namespace Mass.Discrete
variable {n r : ℕ} {p : Fin n → Law} {q : Vec n → ℝ}

theorem jointSupport (x : Vec n) (e : joint p x ≠ 0) (i : Fin n) : 0 < (p i).p (x i) :=
  lt_of_le_of_ne ((p i).nonneg _) (fun z => e (prod_eq_zero (mem_univ _) z.symm))

theorem jointLog (x : Vec n) (e : joint p x ≠ 0) :
    -log (joint p x) = ∑ i, -log ((p i).p (x i)) := by
  rw [joint,log_prod (fun i _ => (jointSupport x e i).ne'),sum_neg_distrib]

/-- Finite test families dominate any prescribed partial cross-entropy sum.
Only positive product atoms are used to define the logarithms. -/
theorem crossPartial (hq : First q) (ac : ∀ x, joint p x = 0 → q x = 0)
    (cv : convexOrder (joint p) q) (U : Finset (Vec n)) :
    ∑ x ∈ U, -log (joint p x) * q x ≤ entropy (joint p) := by
  choose f c nn below eq using fun i => (p i).finiteLog (U.image (fun x => x i))
  let W (i : Fin n) (x : Vec n) := f i (x i) * joint p x
  have pos i x : 0 ≤ W i x := mul_nonneg (nn _ _) (Mass.nn _ _)
  have dom (x) : ∑ i, W i x ≤ negMulLog (joint p x) := by
    unfold W
    rw [← sum_mul,negMulLog,neg_mul,mul_comm (joint p x),← neg_mul]
    by_cases e : joint p x = 0
    · simp [e]
    rw [jointLog x e]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum (fun i _ => below i _ (jointSupport x e i))) (Mass.nn _ _)
  have s (i) : Summable (W i) := Summable.of_nonneg_of_le (pos i)
    (fun x => (single_le_sum (s := univ) (f := fun j => W j x) (fun j _ => pos j x)
      (mem_univ i)).trans (dom x)) (jointFirst p).entSum.summable
  choose v b hv using fun i => cv i (f i) (c i) _ (s i).hasSum
  refine le_trans (b := ∑ i, v i) ?_
    ((sum_le_sum (fun i _ => b i)).trans
      (hasSum_le dom (hasSum_sum (fun i _ => (s i).hasSum)) (jointFirst p).entSum))
  have t (x : Vec n) (hx : x ∈ U) :
      -log (joint p x) * q x = ∑ i, f i (x i) * q x := by
    by_cases e : joint p x = 0
    · simp [ac x e]
    rw [← sum_mul,jointLog x e]
    congr 1
    exact sum_congr rfl fun i _ =>
      (eq i _ (mem_image_of_mem _ hx) (jointSupport x e i)).symm
  rw [sum_congr rfl t,sum_comm]
  exact sum_le_sum fun i _ =>
    ((hv i).summable.sum_le_tsum U (fun x _ => mul_nonneg (nn _ _) (hq.nn _))).trans
      (hv i).tsum_eq.le

theorem relativeEntropy (hq : First q) (ac : ∀ x, joint p x = 0 → q x = 0)
    (cv : convexOrder (joint p) q) :
    ∃ d ≤ entropy (joint p) - entropy q, HasSum (fun x => relative (q x) (joint p x)) d := by
  have g (x) : 0 ≤ -log (joint p x) * q x := mul_nonneg
    (neg_nonneg.mpr (log_nonpos (nn _ _) ((jointFirst p).le _))) (hq.nn x)
  have s := (summable_of_sum_le g (crossPartial hq ac cv)).hasSum
  refine ⟨_, sub_le_sub (hasSum_le_of_sum_le s (crossPartial hq ac cv)) le_rfl,
    (s.sub hq.entSum).congr_fun ?_⟩
  intro x
  by_cases e : q x = 0
  · simp [e,relative]
  rw [relative,log_div e (fun z => e (ac x z)),negMulLog]
  ring
end Mass.Discrete
