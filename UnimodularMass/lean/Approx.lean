import Transfer
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Filter Real
open scoped Topology
namespace Mass
namespace Trunc

variable (p : Law)

def x (i : ℤ) := (i : ℝ) - p.mean

def clip (N : ℕ) (f : ℤ → ℝ) (i : ℤ) := if |x p i| ≤ N then f i else 0

theorem finite (N : ℕ) (f : ℤ → ℝ) : (Function.support (clip p N f)).Finite := by
  apply (Set.finite_Icc ⌈p.mean - N⌉ ⌊p.mean + N⌋).subset
  intro i hi
  have h : |x p i| ≤ N := by
    by_contra h
    exact hi (if_neg h)
  rw [abs_le, x] at h
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

theorem clipSum (N : ℕ) (f : ℤ → ℝ) : Summable (clip p N f) :=
  summable_of_hasFiniteSupport (finite p N f)

theorem inClip (i : ℤ) : ∀ᶠ N : ℕ in atTop, |x p i| ≤ N :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

theorem limit (f : ℤ → ℝ) (h : Summable f) :
    Tendsto (fun N : ℕ => ∑' i, clip p N f i) atTop (𝓝 (∑' i, f i)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun N i => clip p N f i) h.norm
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [inClip p i] with N hN
    simp [clip, hN]
  · filter_upwards with N i
    unfold clip
    split <;> simp

def m1 (i : ℤ) := x p i * p.p i
def m2 (i : ℤ) := (x p i)^2 * p.p i

theorem centered : HasSum (m1 p) 0 := by
  have h : HasSum (fun i : ℤ => (i:ℝ) * p.p i) p.mean := (integrability p).1.hasSum
  unfold m1 x
  simpa only [sub_mul, mul_one, sub_self] using h.sub (p.prob.mul_left p.mean)

theorem varianceSum : HasSum (m2 p) p.variance := (integrability p).2.hasSum

def M (N : ℕ) := ∑' i, clip p N (m1 p) i
def V (N : ℕ) := ∑' i, clip p N (m2 p) i

theorem residual (N : ℕ) : |M p N| * N ≤ p.variance - V p N := by
  have h := (centered p).sub (clipSum p N (m1 p)).hasSum
  have g := (varianceSum p).sub (clipSum p N (m2 p)).hasSum
  have t : HasSum (fun i => (m1 p i - clip p N (m1 p) i) * (N:ℝ)) (-M p N * N) := by
    simpa only [zero_sub, M] using h.mul_right (N:ℝ)
  have b := (norm_tsum_le_tsum_norm t.summable.norm).trans
    (t.summable.norm.tsum_le_tsum (g := fun i => m2 p i - clip p N (m2 p) i)
      (by
        intro i
        simp only [clip]
        split
        · simp
        · rename_i hi
          simp only [sub_zero, norm_eq_abs, abs_mul, m1, m2,
            abs_of_nonneg (p.nonneg i), abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
          rw [mul_right_comm, ← sq_abs (x p i), sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_of_not_ge hi) (abs_nonneg _)) (p.nonneg _)) g.summable)
  rw [t.tsum_eq, g.tsum_eq, norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg
    (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at b
  exact b

def slope (N : ℕ) := M p N / V p N

theorem vlim : Tendsto (V p) atTop (𝓝 p.variance) :=
  limit p _ (varianceSum p).summable

theorem slim (hv : 0 < p.variance) : Tendsto (slope p) atTop (𝓝 0) := by
  have l := limit p _ (centered p).summable
  rw [(centered p).tsum_eq] at l
  have a := l.div (vlim p) hv.ne'
  rw [zero_div] at a
  exact a

def Good (N : ℕ) := 0 < V p N ∧ ∀ i, |x p i| ≤ N → |slope p N * x p i| < 1

theorem eventuallyGood (hv : 0 < p.variance) : ∀ᶠ N in atTop, Good p N := by
  filter_upwards [(vlim p).eventually_const_lt (show p.variance / 2 < p.variance by linarith)]
    with N hn
  have h : 0 < V p N := by linarith
  refine ⟨h, ?_⟩
  intro i hi
  rw [abs_mul, slope, abs_div, abs_of_pos h, div_mul_eq_mul_div, div_lt_iff₀ h, one_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (abs_nonneg (M p N)))
    (lt_of_le_of_lt (residual p N) (by linarith))


def factor (N : ℕ) (i : ℤ) := 1 - slope p N * x p i
def raw (N : ℕ) := clip p N (fun i => factor p N i * p.p i)
def Z (N : ℕ) := ∑' i, raw p N i

variable {p} {N : ℕ}

theorem Good.bounds (h : Good p N) (i : ℤ) (hi : |x p i| ≤ N) :
    0 < factor p N i ∧ factor p N i ≤ 2 := by
  have := abs_lt.mp (h.2 i hi)
  unfold factor
  constructor <;> linarith

theorem Good.rawBounds (h : Good p N) (i : ℤ) :
    0 ≤ raw p N i ∧ raw p N i ≤ 2 * p.p i := by
  unfold raw clip
  split
  · rename_i hi
    exact ⟨mul_nonneg (h.bounds i hi).1.le (p.nonneg i),
      mul_le_mul_of_nonneg_right (h.bounds i hi).2 (p.nonneg i)⟩
  · exact ⟨le_rfl,mul_nonneg (by norm_num) (p.nonneg i)⟩

theorem Good.rawPos (h : Good p N) (i : ℤ) :
    0 < raw p N i ↔ |x p i| ≤ N ∧ 0 < p.p i := by
  unfold raw clip
  split
  · rename_i hi
    simp [hi, mul_pos_iff_of_pos_left (h.bounds i hi).1]
  · rename_i hi
    simp [hi]

theorem between {i j k : ℤ} (a : i ≤ j) (b : j ≤ k)
    (l : |x p i| ≤ N) (u : |x p k| ≤ N) : |x p j| ≤ N := by
  rw [abs_le, x] at l u ⊢
  have e : (i:ℝ) ≤ j := by exact_mod_cast a
  have f : (j:ℝ) ≤ k := by exact_mod_cast b
  constructor <;> linarith

theorem Good.rawLC (_h : Good p N) (i : ℤ) :
    raw p N (i-1) * raw p N (i+1) ≤ raw p N i ^ 2 := by
  by_cases l : |x p (i-1)| ≤ N
  · by_cases u : |x p (i+1)| ≤ N
    · have c := between (j := i) (by omega) (by omega) l u
      simp only [raw, clip, if_pos l, if_pos c, if_pos u]
      rw [mul_mul_mul_comm, mul_pow]
      have a : factor p N (i-1) * factor p N (i+1) ≤ factor p N i ^ 2 := by
        unfold factor x
        push_cast
        linarith [sq_nonneg (slope p N)]
      exact mul_le_mul a (p.lc i) (mul_nonneg (p.nonneg _) (p.nonneg _)) (sq_nonneg _)
    · rw [show raw p N (i+1) = 0 from if_neg u, mul_zero]
      exact sq_nonneg _
  · rw [show raw p N (i-1) = 0 from if_neg l, zero_mul]
    exact sq_nonneg _

theorem Good.zero (h : Good p N) :
    HasSum (fun i => x p i * raw p N i) 0 := by
  have e := (clipSum p N (m1 p)).hasSum.sub
    ((clipSum p N (m2 p)).hasSum.mul_left (slope p N))
  change HasSum _ (M p N - slope p N * V p N) at e
  rw [slope, div_mul_cancel₀ _ h.1.ne', sub_self] at e
  convert e using 1
  funext i
  simp only [raw, clip, factor, slope, m1, m2]
  split <;> ring

variable (p)

theorem rawLim (hv : 0 < p.variance) (i : ℤ) :
    Tendsto (fun N => raw p N i) atTop (𝓝 (p.p i)) := by
  have a := ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((slim p hv).mul_const (x p i))).mul_const (p.p i)
  rw [zero_mul, sub_zero, one_mul] at a
  apply a.congr'
  filter_upwards [inClip p i] with n hn
  simp [raw, clip, factor, hn]

theorem zLim (hv : 0 < p.variance) : Tendsto (Z p) atTop (𝓝 1) := by
  have a := tendsto_tsum_of_dominated_convergence (f := raw p)
    (p.prob.summable.mul_left 2) (rawLim p hv) (by
      filter_upwards [eventuallyGood p hv] with n h i
      rw [norm_eq_abs, abs_of_nonneg (h.rawBounds i).1]
      exact (h.rawBounds i).2)
  rw [p.prob.tsum_eq] at a
  exact a

theorem weightedLim (hv : 0 < p.variance) :
    Tendsto (fun N => ∑' i, x p i ^ 2 * raw p N i) atTop (𝓝 p.variance) := by
  apply tendsto_tsum_of_dominated_convergence (g := m2 p)
    (f := fun N i => x p i ^ 2 * raw p N i) ((varianceSum p).summable.mul_left 2)
  · exact fun i => (rawLim p hv i).const_mul _
  · filter_upwards [eventuallyGood p hv] with n h i
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (h.rawBounds i).1)]
    unfold m2
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.rawBounds i).2 (sq_nonneg _)


variable {p}

theorem normFinite (p : Law) (N : ℕ) :
    (Function.support (fun i => raw p N i / Z p N)).Finite := by
  apply (finite p N (fun i => factor p N i * p.p i)).subset
  intro i hi e
  exact hi (by change raw p N i = 0 at e; simp [e])

def law (h : Good p N) (z : 0 < Z p N) : Law where
  p i := raw p N i / Z p N
  nonneg i := div_nonneg (h.rawBounds i).1 z.le
  prob := by
    have s : HasSum (raw p N) (Z p N) := (clipSum p N _).hasSum
    simpa only [div_self z.ne'] using s.div_const (Z p N)
  interval := by
    intro i j k a b hi hk
    rw [lt_div_iff₀ z, zero_mul, h.rawPos] at hi hk ⊢
    exact ⟨between a b hi.1 hk.1, p.interval i j k a b hi.2 hk.2⟩
  lc := by
    intro i
    rw [div_mul_div_comm, div_pow, ← sq]
    exact div_le_div_of_nonneg_right (h.rawLC i) (sq_nonneg _)
  second := by
    apply summable_of_hasFiniteSupport
    exact Function.HasFiniteSupport.mul_right _ (normFinite p N)

theorem meanLaw (h : Good p N) (z : 0 < Z p N) : (law h z).mean = p.mean := by
  have s := (h.zero.div_const (Z p N)).add ((law h z).prob.mul_left p.mean)
  rw [zero_div, mul_one, zero_add] at s
  rw [← s.tsum_eq]
  apply tsum_congr
  intro i
  change (i:ℝ) * (raw p N i / Z p N) =
    x p i * raw p N i / Z p N + p.mean * (raw p N i / Z p N)
  unfold x
  ring

theorem varLaw (h : Good p N) (z : 0 < Z p N) :
    (law h z).variance = (∑' i, x p i ^ 2 * raw p N i) / Z p N := by
  rw [Law.variance, meanLaw, ← tsum_div_const]
  apply tsum_congr
  intro i
  exact (mul_div_assoc _ _ _).symm

theorem degenerate (p : Law) (hv : ¬ 0 < p.variance) : (Function.support p.p).Finite := by
  apply (Set.finite_singleton ⌊p.mean⌋).subset
  intro i hi
  have b : m2 p i ≤ p.variance :=
    (integrability p).2.le_tsum i (fun k _ => mul_nonneg (sq_nonneg _) (p.nonneg _))
  have hx : x p i = 0 := by
    by_contra hn
    exact hv (lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hn) ((p.nonneg i).lt_of_ne
      (Ne.symm hi))) b)
  rw [x, sub_eq_zero] at hx
  simp [← hx]

end Trunc

open Trunc in
theorem supportedApprox (p : Law) : ∃ f : ℕ → Law,
    (∀ k, (Function.support (f k).p).Finite) ∧ (∀ k, (f k).mean = p.mean) ∧
    (∀ x, Tendsto (fun k => (f k).p x) atTop (𝓝 (p.p x))) ∧
    Tendsto (fun k => (f k).variance) atTop (𝓝 p.variance) ∧
    ∀ k x, p.p x = 0 → (f k).p x = 0 := by
  by_cases hv : 0 < p.variance
  · obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventuallyGood p hv).and
      ((zLim p hv).eventually_const_lt zero_lt_one))
    let g (k : ℕ) := hK (k+K) (Nat.le_add_left _ _)
    refine ⟨fun k => law (g k).1 (g k).2, fun k => normFinite p _, fun k => meanLaw _ _, ?_, ?_, ?_⟩
    · intro i
      have h := ((rawLim p hv i).div (zLim p hv) one_ne_zero).comp (tendsto_add_atTop_nat K)
      rw [div_one] at h
      exact h
    · simp_rw [varLaw]
      have h := ((weightedLim p hv).div (zLim p hv) one_ne_zero).comp (tendsto_add_atTop_nat K)
      rw [div_one] at h
      exact h
    · intro k i hi
      simp [law,raw,clip,hi]
  · exact ⟨fun _ => p, fun _ => degenerate p hv, fun _ => rfl,
      fun _ => tendsto_const_nhds, tendsto_const_nhds, fun _ _ e => e⟩


theorem approximation : Approximation := by
  intro p
  obtain ⟨q,finite,means,atoms,vars,_⟩ := supportedApprox p
  exact ⟨q,finite,means,atoms,vars⟩

theorem sharpOfFinite (upper : FourierEstimate) (lower : Splitting) : SharpClaim :=
  sharpReduction approximation upper lower

theorem originalOfFinite (upper : FourierEstimate) (lower : Splitting) : Claim :=
  weaken (sharpOfFinite upper lower)

end Mass

