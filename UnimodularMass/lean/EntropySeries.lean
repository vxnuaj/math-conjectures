import CountableLaw
noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass.Discrete
variable {α β : Type} {n : ℕ} {P : Vec n → ℝ} {p : α → ℝ}

theorem laplaceSum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun x : Vec n => exp (-t * size x)) := by
  let g (z : ℤ) := exp (-t * |(z:ℝ)|)
  have sm : Summable g := by simpa [g] using (discreteLaplace 0 t ht).summable
  let d := ∑' z, g z
  apply summable_of_sum_le (c := ∏ _i : Fin n, d) (fun x => (exp_pos _).le)
  intro S
  let T (i : Fin n) := S.image (fun x => x i)
  have e : S ⊆ Fintype.piFinset T :=
    fun x hx => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  simp only [size,mul_sum,exp_sum]
  refine (sum_le_sum_of_subset_of_nonneg e (fun x _ _ => prod_nonneg
    (fun i _ => (exp_pos _).le))).trans ?_
  rw [← prod_univ_sum T (fun _ => g)]
  exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (fun i _ => sm.sum_le_tsum (T i) fun _ _ => (exp_pos _).le)

theorem cross {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ac : q = 0 → p = 0) :
    negMulLog p ≤ q - p * log q := by
  rcases hp.eq_or_lt with z|pos
  · simpa [← z] using hq
  have h := divergenceNN hp hq ac
  rw [divergenceTerm,relative,log_div pos.ne' (fun e => pos.ne' (ac e))] at h
  unfold negMulLog
  linarith

theorem crossExp (t x : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    negMulLog p ≤ exp (-t*x) + t*(x*p) := by
  have le := cross hp (exp_pos (-t*x)).le (fun e => False.elim ((exp_pos _).ne' e))
  rw [log_exp] at le
  linarith

theorem First.entSum (h : First P) : HasSum (fun x => negMulLog (P x)) (entropy P) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun x => negMulLog_nonneg (h.nn x) (h.le x))
    (fun x => crossExp 1 (size x) (h.nn x))
    ((laplaceSum n zero_lt_one).add (h.sizeSum.mul_left 1))

theorem domEnt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q ≤ 1) (e : p ≤ 2*q) :
    negMulLog p ≤ q + 2 * negMulLog q := by
  have le := cross hp hq (fun z => le_antisymm (e.trans (by rw [z,mul_zero])) hp)
  unfold negMulLog at *
  linarith [mul_le_mul_of_nonpos_right e (log_nonpos hq h)]

theorem entropyConverges (hp : Prob p) (hs : Summable (fun x => negMulLog (p x)))
    {f : ℕ → α → ℝ} (hf : ∀ k, Prob (f k)) (d : ∀ k x, f k x ≤ 2 * p x)
    (lim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (p x))) :
    Tendsto (fun k => entropy (f k)) atTop (𝓝 (entropy p)) := by
  refine tendsto_tsum_of_dominated_convergence (hp.norm.summable.add (hs.mul_left 2))
    (fun x => (continuous_negMulLog.tendsto _).comp (lim x)) ?_
  filter_upwards with k x
  rw [Real.norm_eq_abs,abs_of_nonneg (negMulLog_nonneg ((hf k).nn x) ((hf k).le x))]
  exact domEnt ((hf k).nn x) (hp.nn x) (hp.le x) (d k x)

theorem imageConverges (hp : Prob p) {f : ℕ → α → ℝ} (hf : ∀ k, Prob (f k))
    (d : ∀ k x, f k x ≤ 2 * p x)
    (lim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (p x))) (g : α → β) (y : β) :
    (∀ k, mapLaw (f k) g y ≤ 2 * mapLaw p g y) ∧
    Tendsto (fun k => mapLaw (f k) g y) atTop (𝓝 (mapLaw p g y)) := by
  have sm := (hp.norm.summable.subtype (g ⁻¹' {y})).mul_left 2
  constructor
  · intro k
    rw [mapLaw,mapLaw,← tsum_mul_left]
    exact ((hf k).norm.summable.subtype _).tsum_le_tsum (fun x => d _ x) sm
  refine tendsto_tsum_of_dominated_convergence sm (fun x => lim x) ?_
  filter_upwards with k x
  rw [Real.norm_eq_abs,abs_of_nonneg ((hf k).nn x)]
  exact d _ x

end Mass.Discrete
