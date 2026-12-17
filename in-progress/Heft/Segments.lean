import Heft.Small
namespace Heft
open Finset

def total (b s : ℝ) := ∑ j ∈ range 21, W (b + ((j:ℝ)-10)*s)
def valZ (b s : ℤ) : ℤ :=
  ∑ j ∈ range 21, evalZ jumps (b + ((j:ℤ)-10)*s)

def aligned (b x y : ℤ) : Bool :=
  (List.range 21).all fun j =>
    clearZ jumps (b + ((j:ℤ)-10)*x) (b + ((j:ℤ)-10)*y)

lemma eval_total (b s : ℤ) : total b s = (valZ b s : ℝ) := by
  unfold total valZ
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [← cast_eval]
  push_cast
  rfl

lemma linear_total {b x y : ℤ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : aligned b x y = true) :
    total b (blend p x y) = blend p (valZ b x) (valZ b y) := by
  rw [← eval_total,← eval_total]
  unfold total
  conv_rhs => unfold blend
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hc := cast_clear (List.all_eq_true.mp h j (List.mem_range.mpr (mem_range.mp hj)))
  push_cast at hc
  have e : (b:ℝ) + ((j:ℝ)-10)*blend p x y =
      blend p (b + ((j:ℝ)-10)*x) (b + ((j:ℝ)-10)*y) := by unfold blend; ring
  rw [e]
  exact affine hp hp' hc

-- The gap is A(1-p)^2 + Dp(1-p) + Bp^2. In the negative
-- cross-term case compare the squares of the two nonnegative sides.
def psd (A D B : ℤ) := decide (0 ≤ A ∧ 0 ≤ B ∧ (0 ≤ D ∨ D^2 ≤ 4*A*B))

private lemma quadratic {A D B u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 ≤ A ∧ 0 ≤ B ∧ (0 ≤ D ∨ D^2 ≤ 4*A*B)) :
    0 ≤ A*u^2 + D*u*v + B*v^2 := by
  obtain ⟨ha,hb,hd⟩ := h
  rcases hd with hd|hd
  · positivity
  · have hh : (-D*u*v)^2 ≤ (A*u^2+B*v^2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ u^2*v^2 by positivity),
        sq_nonneg (A*u^2-B*v^2)]
    have := le_of_sq_le_sq hh (show 0 ≤ A*u^2+B*v^2 by positivity)
    linarith

def test (x y a b : ℤ) : Bool :=
  psd (253915366005-2*x*a) (507830732010-2*x*b-2*y*a) (253915366005-2*y*b)

lemma test_sound {x y a b : ℤ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : test x y a b = true) :
    blend p x y * blend p a b ≤ (253915366005/2) := by
  simp only [test,psd,decide_eq_true_eq] at h
  have he : 0 ≤ (253915366005-2*(x:ℝ)*a) ∧ 0 ≤ (253915366005-2*(y:ℝ)*b) ∧
      (0 ≤ 507830732010-2*(x:ℝ)*b-2*y*a ∨
        (507830732010-2*(x:ℝ)*b-2*y*a)^2 ≤ 4*(253915366005-2*(x:ℝ)*a)*(253915366005-2*(y:ℝ)*b)) :=
    by exact_mod_cast h
  have := quadratic (sub_nonneg.mpr hp') hp he
  unfold blend
  linarith

def interval (b x y : ℤ) :=
  aligned b x y && test x y (valZ b x) (valZ b y)

def chain (b stop : ℤ) : ℤ → List ℤ → Bool
  | x, [] => decide (x = stop) && decide (2*x * valZ b x ≤ 253915366005)
  | x, y::ys => interval b x y && chain b stop y ys

theorem chain_sound {b stop x : ℤ} {xs : List ℤ} (h : chain b stop x xs = true)
    {s : ℝ} (hl : x ≤ s) (hr : s ≤ stop) : s * total b s ≤ (253915366005/2) := by
  -- Include the right endpoint in the last nonempty segment.
  induction xs generalizing x with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h,he⟩ := h
    subst x
    have : s = (stop:ℝ) := le_antisymm hr hl
    subst s
    rw [eval_total]
    have hreal : 2*(stop:ℝ) * valZ b stop ≤ 253915366005 := by exact_mod_cast he
    linarith
  | cons y ys ih =>
    rw [chain, Bool.and_eq_true,interval,Bool.and_eq_true] at h
    by_cases hy : s ≤ y
    · obtain ⟨p,hp,hp',rfl⟩ := between hl hy
      rw [linear_total hp hp' h.1.1]
      exact test_sound hp hp' h.1.2
    · exact ih h.2 (le_of_not_ge hy)
end Heft
