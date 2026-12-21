import Mass
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

noncomputable section
open Finset Filter Real
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ}

def joint (p : Fin n → Law) (x : Vec n) := ∏ i, (p i).p (x i)

theorem nn (p : Fin n → Law) (x : Vec n) : 0 ≤ joint p x :=
  prod_nonneg fun i _ => (p i).nonneg _

theorem normalized (p : Fin n → Law) : HasSum (joint p) 1 := by
  induction n with
  | zero => simpa [joint] using hasSum_unique (joint p)
  | succ n ih =>
    let q : Fin n → Law := fun i => p i.succ
    have s := (p 0).prob.mul (ih q) ((p 0).prob.summable.mul_of_nonneg
      (ih q).summable (p 0).nonneg (nn q))
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff.mp
    rw [mul_one] at s
    convert s using 1 <;> try rfl
    funext x
    simp [Function.comp, joint, Fin.prod_univ_succ, q]

theorem detPositive (A : Mat r n) (p : Fin n → Law) : 0 < (S A p).det := by
  have v : (Matrix.diagonal fun i => (p i).variance).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i =>
      tsum_nonneg fun k => mul_nonneg (sq_nonneg _) ((p i).nonneg _)
  have d : (Matrix.diagonal fun _ : Fin r => (1:ℝ)/12).PosDef :=
    Matrix.PosDef.diagonal fun _ => by norm_num
  simpa [S] using (d.posSemidef_add (v.mul_mul_conjTranspose_same (liftA A))).det_pos

/-- Any bounded event sum converges when the atom masses converge to a law. -/
theorem eventLimit {ι : Type*} (p : ι → ℝ) (f : ℕ → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ k i, 0 ≤ f k i)
    (tot : HasSum p 1) (unit : ∀ k, HasSum (f k) 1)
    (lim : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (p i)))
    (E : ι → Prop) [DecidablePred E] :
    Tendsto (fun k => ∑' i, if E i then f k i else 0) atTop
      (𝓝 (∑' i, if E i then p i else 0)) := by
  let m (u : ι → ℝ) (e : ι → Prop) [DecidablePred e] (i : ι) := if e i then u i else 0
  have nnm (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (e : ι → Prop) [DecidablePred e] (i : ι) :
      0 ≤ m u e i := by unfold m; split <;> simp [hu]
  have sm (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ts : HasSum u 1)
      (e : ι → Prop) [DecidablePred e] : Summable (m u e) :=
    ts.summable.of_nonneg_of_le (nnm u hu e) fun i => by unfold m; split <;> simp [hu]
  have add (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ts : HasSum u 1) :
      ∑' i, m u E i + ∑' i, m u (fun x => ¬E x) i = 1 := by
    rw [← (sm u hu ts E).tsum_add (sm u hu ts (fun x => ¬ E x)), ← ts.tsum_eq]
    apply tsum_congr
    intro i
    by_cases h : E i <;> simp [m, h]
  have low (e : ι → Prop) [DecidablePred e] (a : ℝ) (ha : a < ∑' i, m p e i) :
      ∀ᶠ k in atTop, a < ∑' i, m (f k) e i := by
    obtain ⟨s, hs⟩ := ((sm p hp tot e).hasSum.eventually (lt_mem_nhds ha)).exists
    have h : Tendsto (fun k => ∑ i ∈ s, m (f k) e i) atTop (𝓝 (∑ i ∈ s, m p e i)) := by
      apply tendsto_finsetSum
      intro i _
      by_cases hi : e i
      · simpa only [m, if_pos hi] using lim i
      · simp [m, hi]
    filter_upwards [h.eventually (lt_mem_nhds hs)] with k hk
    exact lt_of_lt_of_le hk ((sm _ (hf k) (unit k) e).sum_le_tsum s (fun i _ => nnm _ (hf k) e i))
  refine tendsto_order.2 ⟨low E, ?_⟩
  intro b hb
  change ∑' i, m p E i < b at hb
  filter_upwards [low (fun i => ¬ E i) (1-b) (by linarith [add p hp tot])] with k hk
  change ∑' i, m (f k) E i < b
  linarith [add _ (hf k) (unit k)]

theorem massLimit (A : Mat r n) (p : Fin n → Law) (q : ℕ → Fin n → Law)
    (lim : ∀ i x, Tendsto (fun k => (q k i).p x) atTop (𝓝 ((p i).p x)))
    (y : Vec r) : Tendsto (fun k => mass A (q k) y) atTop (𝓝 (mass A p y)) :=
  eventLimit (joint p) (fun k => joint (q k)) (nn p) (fun k => nn (q k))
    (normalized p) (fun k => normalized (q k))
    (fun x => tendsto_finsetProd _ fun i _ => lim i (x i)) (fun x => A *ᵥ x = y)

theorem detLimit (A : Mat r n) (p : Fin n → Law) (q : ℕ → Fin n → Law)
    (lim : ∀ i, Tendsto (fun k => (q k i).variance) atTop (𝓝 (p i).variance)) :
    Tendsto (fun k => (S A (q k)).det) atTop (𝓝 (S A p).det) := by
  have h : Continuous (fun v : Fin n → ℝ => (liftA A * Matrix.diagonal v * (liftA A)ᵀ +
      Matrix.diagonal (fun _ : Fin r => (1:ℝ)/12)).det) :=
    (((continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const).add
      continuous_const).matrix_det
  exact (h.tendsto _).comp (tendsto_pi_nhds.mpr lim)

def Bounded (p : Fin n → Law) := ∀ i, (Function.support (p i).p).Finite

/-- This is an obligation concerning only a single coordinate. -/
def Approximation : Prop :=
  ∀ p : Law, ∃ f : ℕ → Law, (∀ k, (Function.support (f k).p).Finite) ∧
    (∀ k, (f k).mean = p.mean) ∧
    (∀ x, Tendsto (fun k => (f k).p x) atTop (𝓝 (p.p x))) ∧
    Tendsto (fun k => (f k).variance) atTop (𝓝 p.variance)

/-- Scalar data needed along one run of the column contraction argument.
The low-inclusion case records integrated arithmetic means over bases. -/
inductive UpperStep : ℕ → ℝ → ℝ → Prop where
  | average {r m : ℕ} {D Q : ℝ} (B : Finset (Finset (Fin m))) (h : Fin m → ℝ)
      (p M : Finset (Fin m) → ℝ)
      (hD : 0 < D) (hQ : 0 ≤ Q)
      (hn : ∀ i, 0 ≤ h i) (rank : ∑ i, h i = r)
      (pn : ∀ t ∈ B, 0 ≤ p t) (tot : ∑ t ∈ B, p t = 1)
      (integrals : ∀ t ∈ B, D * p t * (M t)^2 ≤ ∏ i ∈ t, h i)
      (majorant : Q ≤ ∑ t ∈ B, p t * M t) : UpperStep r D Q
  | contraction {k : ℕ} {D E P Q v h : ℝ}
      (hD : 0 < D) (hh : 1/2 < h) (link : v * E = h * D)
      (hE : 0 ≤ E) (peel : v * P^2 ≤ Q^2) (rest : UpperStep k E Q) :
      UpperStep (k+1) D P

theorem UpperStep.bound {D Q : ℝ} (s : UpperStep r D Q) : D * Q^2 ≤ exp r := by
  induction s with
  | average B h p M hD hQ hn rank pn tot integrals majorant =>
    have H := basisBound univ B h p M _ hD (fun t _ => subset_univ t)
      (fun i _ => hn i) pn tot integrals
    rw [rank] at H
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ majorant 2) hD.le).trans H
  | contraction hD hh link hE peel rest ih =>
    exact contract _ _ _ _ _ _ _ hD hh link hE peel ih

/-- Obligation to augment by noise and supply Fourier and contraction data. -/
def FourierEstimate : Prop :=
  ∀ (r n : ℕ) (A : Mat r n), A.IsTotallyUnimodular →
    ∀ p : Fin n → Law, Bounded p → ∀ y,
    ∃ α Q : ℝ, 9/10 ≤ α ∧ α^r * mass A p y ≤ Q ∧ UpperStep r (S A p).det Q

/-- The entropy construction must supply the following scalar data for
each finite product with integral projected mean. -/
def Splitting : Prop :=
  ∀ (r n : ℕ) (A : Mat r n), A.IsTotallyUnimodular →
    ∀ p : Fin n → Law, Bounded p → ∀ b, Central A p b →
    0 < mass A p b ∧ ∃ d : ℕ → ℝ,
    -log (mass A p b) ≤ d 0 ∧
    2*d 0 ≤ d 1 + (log (S A p).det + r * log (2*π*exp 1))/2 ∧
    (∀ j : ℕ, 1 ≤ j → 2*d j ≤ d (j+1) + (log (S A p).det + r * log (2*π*exp 1))/2 +
      j*(r * log 2 / 2) - r * log (3/2) / 2) ∧
    Tendsto (fun j : ℕ => d j / 2^j) atTop (𝓝 0)

def constant := 4 * π * exp 1 * √(2/3)

theorem lowerSharp (r : ℕ) (D P : ℝ) (hD : 0 < D) (hP : 0 < P)
    (d : ℕ → ℝ) (start : -log P ≤ d 0)
    (first : 2*d 0 ≤ d 1 + (log D + r * log (2*π*exp 1))/2)
    (split : ∀ j : ℕ, 1 ≤ j → 2*d j ≤ d (j+1) + (log D + r * log (2*π*exp 1))/2 +
      j*(r * log 2 / 2) - r * log (3/2) / 2)
    (tail : Tendsto (fun j : ℕ => d j / 2^j) atTop (𝓝 0)) :
    1 / (√constant)^r / √D ≤ P := by
  have h := telescope d _ _ _ first split tail
  unfold constant
  apply (log_le_log_iff (by positivity) hP).mp
  rw [log_div (by positivity) (by positivity), log_div one_ne_zero (by positivity),
      log_one, log_pow, log_sqrt (by positivity), log_sqrt hD.le,
      log_mul (by positivity) (by positivity), log_sqrt (by norm_num),
      show 4 * π * exp 1 = 2*(2 * π * exp 1) by ring,
      log_mul (by norm_num) (by positivity), show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num, log_inv]
  linarith

def SharpClaim : Prop :=
  ∀ (r n : ℕ) (A : Mat r n), A.IsTotallyUnimodular → ∀ p : Fin n → Law,
    (∀ y, mass A p y ≤ 2^r / √(S A p).det) ∧
    (∀ b, Central A p b → 1 / (√constant)^r / √(S A p).det ≤ mass A p b)

/-- Conditional reduction. None of the three inputs is postulated as an axiom. -/
theorem sharpReduction (approximation : Approximation) (fourier : FourierEstimate)
    (splitting : Splitting) : SharpClaim := by
  intro r n A hA p
  choose f finite means atoms vars using fun i => approximation (p i)
  let q (k : ℕ) (i : Fin n) := f i k
  have bd (k : ℕ) : Bounded (q k) := fun i => finite i k
  have m := massLimit A p q atoms
  have d := (detLimit A p q vars).sqrt
  have pos := (sqrt_pos.mpr (detPositive A p)).ne'
  constructor
  · intro y
    apply le_of_tendsto_of_tendsto (m y) (tendsto_const_nhds.div d pos)
    filter_upwards with k
    obtain ⟨α,Q,hα,e,h⟩ := fourier r n A hA (q k) (bd k) y
    exact upperNoise r _ Q _ α (detPositive A (q k)) hα e h.bound
  · intro b hb
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.div d pos) (m b)
    filter_upwards with k
    have center : Central A (q k) b := by
      unfold Central
      simp only [q, means]; exact hb
    obtain ⟨h,d',a,c,g,t⟩ := splitting r n A hA (q k) (bd k) b center
    exact lowerSharp r _ _ (detPositive A (q k)) h d' a c g t

theorem weaken (s : SharpClaim) : Claim := by
  intro r n A hA p
  obtain ⟨up,low⟩ := s r n A hA p
  constructor
  · intro y
    exact (up y).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (sqrt_nonneg _))
  · intro b hb
    have hc : constant ≤ 4*π*exp 1 := by
      unfold constant
      exact mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr (by norm_num))
    refine le_trans ?_ (low b hb)
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have hp : 0 < constant := by unfold constant; positivity
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hc) _)

theorem reduction (approximation : Approximation) (fourier : FourierEstimate)
    (splitting : Splitting) : Claim :=
  weaken (sharpReduction approximation fourier splitting)
end Mass

namespace Mass
variable {n r : ℕ}

/-- First and centered second moments in the specification really converge. -/
theorem integrability (p : Law) :
    Summable (fun k : ℤ => (k : ℝ) * p.p k) ∧
    Summable (fun k : ℤ => ((k:ℝ)-p.mean)^2 * p.p k) := by
  constructor
  · apply Summable.of_norm_bounded (p.prob.summable.add p.second)
    intro k
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg k)]
    have a : |(k:ℝ)| ≤ 1+(k:ℝ)^2 := by
      nlinarith [sq_nonneg (|(k:ℝ)|-1), sq_abs (k:ℝ)]
    simpa [add_mul] using mul_le_mul_of_nonneg_right a (p.nonneg k)
  · apply Summable.of_norm_bounded ((p.second.mul_left 2).add
      (p.prob.summable.mul_left (2*p.mean^2)))
    intro k
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (p.nonneg k))]
    have a : ((k:ℝ)-p.mean)^2 ≤ 2*(k:ℝ)^2+2*p.mean^2 := by
      nlinarith [sq_nonneg ((k:ℝ)+p.mean)]
    simpa [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right a (p.nonneg k)

/-- Both estimates, unconditionally, for the zero matrix in every dimension. -/
theorem zeroMatrix (p : Fin n → Law) :
    (∀ y, mass (0 : Mat r n) p y ≤ 8^r / √(S (0 : Mat r n) p).det) ∧
    (∀ b, Central (0 : Mat r n) p b →
      1 / (√(4 * π * exp 1))^r / √(S (0 : Mat r n) p).det ≤ mass (0 : Mat r n) p b) := by
  have hz : liftA (0 : Mat r n) = 0 := Matrix.map_zero _ (by simp)
  have det : (S (0 : Mat r n) p).det = (1/12:ℝ)^r := by
    simp [S, hz, Matrix.det_diagonal]
  have z : mass (0 : Mat r n) p 0 = 1 := by
    simpa [mass, joint] using (normalized p).tsum_eq
  constructor
  · intro y
    rw [det]
    by_cases hy : y = 0
    · rw [hy, z, le_div_iff₀ (by positivity), one_mul]
      exact (sqrt_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (one_le_pow₀ (by norm_num))
    · have a : mass (0 : Mat r n) p y = 0 := by simp [mass, Ne.symm hy]
      rw [a]; positivity
  · intro b hb
    unfold Central at hb
    rw [hz, Matrix.zero_mulVec] at hb
    have eq : b = 0 := by
      ext i
      simpa using (congrFun hb i).symm
    rw [eq, z, det, div_le_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [one_pow, mul_pow, sq_sqrt (by positivity), pow_right_comm,
      sq_sqrt (by positivity), ← mul_pow]
    apply one_le_pow₀
    nlinarith [pi_gt_three, exp_one_gt_d9]
end Mass
