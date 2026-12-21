import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Abel

noncomputable section
open Finset Filter Real
open scoped Topology Matrix
namespace Mass

structure Law where
  p : ℤ → ℝ
  nonneg : ∀ k, 0 ≤ p k
  prob : HasSum p 1
  interval : ∀ i j k, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j
  lc : ∀ i, p (i-1) * p (i+1) ≤ p i ^ 2
  second : Summable fun k : ℤ => (k : ℝ)^2 * p k

def Law.mean (p : Law) := ∑' k : ℤ, (k : ℝ) * p.p k
def Law.variance (p : Law) := ∑' k : ℤ, ((k : ℝ) - p.mean)^2 * p.p k

variable {n r : ℕ}
abbrev Mat (r n : ℕ) := Matrix (Fin r) (Fin n) ℤ
abbrev Vec (n : ℕ) := Fin n → ℤ
def liftA (A : Mat r n) : Matrix (Fin r) (Fin n) ℝ := A.map Int.cast
def S (A : Mat r n) (p : Fin n → Law) :=
  liftA A * Matrix.diagonal (fun i => (p i).variance) * (liftA A)ᵀ +
    Matrix.diagonal (fun _ : Fin r => (1:ℝ)/12)
def mass (A : Mat r n) (p : Fin n → Law) (y : Vec r) : ℝ :=
  ∑' x : Vec n, if A *ᵥ x = y then ∏ i, (p i).p (x i) else 0
def Central (A : Mat r n) (p : Fin n → Law) (b : Vec r) : Prop :=
  liftA A *ᵥ (fun i => (p i).mean) = fun j => (b j : ℝ)

/-- Specification of the original two estimates. The upper assertion is pointwise. -/
def Claim : Prop :=
  ∀ (r n : ℕ) (A : Mat r n), A.IsTotallyUnimodular → ∀ p : Fin n → Law,
    (∀ y, mass A p y ≤ 8^r / √(S A p).det) ∧
    (∀ b, Central A p b → 1 / (√(4 * π * exp 1))^r / √(S A p).det ≤ mass A p b)

/-- The improved cost at all splits after the first. -/
theorem halfScale {m : ℝ} (hm : 2 ≤ m) :
    m^2 / (2*m-1) ≤ (2/3)*m ∧ 1 ≤ (2/3)*m := by
  refine ⟨(div_le_iff₀ (by linarith : 0 < 2*m-1)).2 ?_, by linarith⟩
  nlinarith

/-- d j denotes the unnormalized optimum for 2^j copies. -/
theorem telescope (d : ℕ → ℝ) (c a g : ℝ)
    (first : 2*d 0 ≤ d 1 + c)
    (split : ∀ j : ℕ, 1 ≤ j → 2*d j ≤ d (j+1) + c + j*a - g)
    (tail : Tendsto (fun j : ℕ => d j / 2^j) atTop (𝓝 0)) :
    d 0 ≤ c + a - g/2 := by
  have step (j : ℕ) (hj : 1 ≤ j) :
      2*d 0 - 2*c - 2*a + g ≤
        2 * (d j - (c + (j+1)*a - g)) / 2^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num; linarith
    | succ j hj ih =>
      apply ih.trans
      rw [pow_succ, mul_comm ((2:ℝ)^j), ← div_div, Nat.cast_succ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [split j hj]
  have h0 : Tendsto (fun j : ℕ => 1 / (2:ℝ)^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have h1 : Tendsto (fun j : ℕ => (j:ℝ) / 2^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have lim : Tendsto (fun j : ℕ => 2 * (d j - (c + (j+1)*a - g)) / 2^j) atTop (𝓝 0) := by
    convert ((tail.sub ((h0.const_mul c).add (((h1.add h0).mul_const a)) |>.sub
      (h0.const_mul g))).const_mul 2) using 1
    · funext j; ring
    · norm_num
  linarith [ge_of_tendsto lim (eventually_atTop.2 ⟨1, step⟩)]

/-- Fixed first moments cancel the linear part of the crossing polynomial. -/
theorem crossing {ι : Type*} (s : Finset ι) (x p q : ι → ℝ) (a b : ℝ)
    (massEq : ∑ i ∈ s, q i = ∑ i ∈ s, p i)
    (meanEq : ∑ i ∈ s, x i * q i = ∑ i ∈ s, x i * p i)
    (sign : ∀ i ∈ s, (x i-a)*(x i-b)*(q i-p i) ≤ 0) :
    ∑ i ∈ s, (x i)^2 * q i ≤ ∑ i ∈ s, (x i)^2 * p i := by
  have h : ∑ i ∈ s, (x i)^2*q i - ∑ i ∈ s, (x i)^2*p i -
      (a+b)*(∑ i ∈ s, x i*q i - ∑ i ∈ s, x i*p i) +
      a*b*(∑ i ∈ s, q i - ∑ i ∈ s, p i) ≤ 0 := by
    simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_nonpos
    intro i hi
    apply le_trans _ (sign i hi)
    apply le_of_eq
    ring
  rw [massEq, meanEq] at h
  linarith

section Boxes
variable (A : Mat r n)
def fiber (s : Finset (Vec n)) (b : Vec r) := s.filter fun x => A *ᵥ x = b
def cut (s : Finset (Vec n)) (d : Vec n) := s.filter fun x => x-d ∈ s
def diffs (s : Finset (Vec n)) := (s ×ˢ s).image fun z => z.1-z.2

theorem pairs (s : Finset (Vec n)) (b : Vec r) :
    (fiber A s b).card ^ 2 = ∑ d ∈ diffs s,
      if A *ᵥ d = 0 then (fiber A (cut s d) b).card else 0 := by
  let f := fiber A s b
  let D : Vec n × Vec n → Vec n := fun z => z.1-z.2
  have cover : ((f ×ˢ f).filter fun z => D z ∈ diffs s) = f ×ˢ f := by
    apply filter_true_of_mem
    intro z hz
    obtain ⟨h,k⟩ := mem_product.mp hz
    exact mem_image.mpr ⟨z, mem_product.mpr
      ⟨(mem_filter.mp h).1,(mem_filter.mp k).1⟩, rfl⟩
  rw [sq, ← card_product, ← cover, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : A *ᵥ d = 0
  · rw [if_pos hd]
    apply card_bij (fun z _ => z.1)
    · rintro ⟨x,y⟩ hz
      simp only [D, f, fiber, mem_filter, mem_product] at hz
      simp only [cut, fiber, mem_filter, ← hz.2, sub_sub_cancel]
      exact ⟨⟨hz.1.1.1,hz.1.2.1⟩,hz.1.1.2⟩
    · rintro ⟨x,y⟩ h ⟨z,w⟩ k e
      change x = z at e
      subst z
      have eq : x-y = x-w := (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
      rw [sub_right_injective.eq_iff.mp eq]
    · intro x hx
      simp only [fiber, cut, mem_filter] at hx
      refine ⟨(x,x-d), ?_, rfl⟩
      simp [f, fiber, D, hx.1.1, hx.1.2, hx.2, Matrix.mulVec_sub, hd]
  · rw [if_neg hd, card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨x,y⟩ h
    simp only [f, fiber, mem_filter, mem_product, D] at h
    apply hd
    rw [← h.2, Matrix.mulVec_sub, h.1.1.2, h.1.2.2, sub_self]

theorem smaller (s : Finset (Vec n)) (hs : s.Nonempty) (d : Vec n) (hd : d ≠ 0) :
    cut s d ⊂ s := by
  refine ⟨filter_subset _ _, fun h => hd ?_⟩
  funext i
  obtain ⟨x,hx,hmax⟩ := exists_max_image s (fun x => x i) hs
  obtain ⟨y,hy,hmin⟩ := exists_max_image s (fun y => -y i) hs
  have a := hmax (x-d) (mem_filter.mp (h hx)).2
  have b := hmin (y-d) (mem_filter.mp (h hy)).2
  simp only [Pi.sub_apply, Pi.zero_apply] at a b ⊢
  omega

/-- C is a family of finite sets with common central image b, closed under
kernel cuts. Only the existence of a central point uses integrality. -/
theorem central (b : Vec r) (C : Finset (Vec n) → Prop)
    (occupy : ∀ s, C s → s.Nonempty → (fiber A s b).Nonempty)
    (closed : ∀ s, C s → ∀ d, A *ᵥ d = 0 → C (cut s d))
    (y : Vec r) (s : Finset (Vec n)) (hs : C s) :
    (fiber A s y).card ≤ (fiber A s b).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · have hb := card_pos.mpr (occupy s hs he)
      obtain ⟨x,hx⟩ := he
      have hz : (0 : Vec n) ∈ diffs s :=
        mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,sub_self x⟩
      have e (z : Vec r) := pairs A s z
      have eq0 : cut s 0 = s := by simp [cut]
      simp only [← add_sum_erase _ _ hz, Matrix.mulVec_zero, if_true, eq0] at e
      have aux : (fiber A s y).card^2 + (fiber A s b).card ≤
          (fiber A s b).card^2 + (fiber A s y).card := by
        rw [e y, e b, add_right_comm, add_right_comm (fiber A s b).card, add_comm (fiber A s b).card]
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro d hd
        split
        · rename_i hk
          exact ih _ (smaller s ⟨x,hx⟩ d (mem_erase.mp hd).1) (closed s hs d hk)
        · exact le_rfl
      by_contra! h
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp he, fiber]
end Boxes

/-- Basis average after pointwise weighted AM-GM and integration. -/
theorem basisBound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : Finset (Finset ι)) (h : ι → ℝ) (p M : Finset ι → ℝ) (D : ℝ)
    (hD : 0 < D) (sub : ∀ t ∈ B, t ⊆ s) (hn : ∀ i ∈ s, 0 ≤ h i)
    (pn : ∀ t ∈ B, 0 ≤ p t) (tot : ∑ t ∈ B, p t = 1)
    (integrals : ∀ t ∈ B, D * p t * (M t)^2 ≤ ∏ i ∈ t, h i) :
    D * (∑ t ∈ B, p t * M t)^2 ≤ exp (∑ i ∈ s, h i) := by
  let m := ∑ t ∈ B, p t * M t
  have v : 0 ≤ ∑ t ∈ B, p t * ((M t)^2 - 2*m*M t + m^2) := by
    apply sum_nonneg
    intro t ht
    exact mul_nonneg (pn t ht) (by nlinarith [sq_nonneg (M t - m)])
  have va : m^2 ≤ ∑ t ∈ B, p t * (M t)^2 := by
    simp only [mul_add, mul_sub, mul_left_comm (p _) (2*m), sum_add_distrib,
      sum_sub_distrib, ← sum_mul, ← mul_sum, tot] at v
    change 0 ≤ _ - 2*m*m + 1*m^2 at v
    linarith
  calc
    _ ≤ D * ∑ t ∈ B, p t * (M t)^2 := mul_le_mul_of_nonneg_left va hD.le
    _ ≤ ∑ t ∈ B, ∏ i ∈ t, h i := by
      rw [mul_sum]; exact sum_le_sum fun t ht => by rw [← mul_assoc]; exact integrals t ht
    _ ≤ ∑ t ∈ s.powerset, ∏ i ∈ t, h i := by
      apply sum_le_sum_of_subset_of_nonneg (fun t ht => mem_powerset.mpr (sub t ht))
      exact fun t ht _ => prod_nonneg fun i hi => hn i (mem_powerset.mp ht hi)
    _ ≤ _ := by
      rw [← prod_one_add, exp_sum]
      apply prod_le_prod (fun i hi => add_nonneg zero_le_one (hn i hi))
      exact fun i _ => by rw [add_comm]; exact add_one_le_exp _

/-- Finite log-sum inequality on the support of the first law. -/
theorem cost {ι : Type*} (s : Finset ι) (q p : ι → ℝ) (P : ℝ)
    (hq : ∀ i ∈ s, 0 < q i) (hp : ∀ i ∈ s, 0 < p i)
    (hP : 0 < P) (one : ∑ i ∈ s, q i = 1) (part : ∑ i ∈ s, p i ≤ P) :
    -log P ≤ ∑ i ∈ s, q i * log (q i / p i) := by
  have h : ∑ i ∈ s, (-q i * log (q i / p i) - q i * log P) ≤
      ∑ i ∈ s, ((p i) * P⁻¹ - q i) := by
    apply sum_le_sum
    intro i hi
    have a := hq i hi
    have b := hp i hi
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < p i / (q i * P) by positivity)) a.le
    rw [log_div b.ne' (by positivity), log_mul a.ne' hP.ne'] at e
    rw [log_div a.ne' b.ne']
    have e' : q i * (p i / (q i * P) - 1) = p i * P⁻¹ - q i := by field_simp
    rw [e'] at e
    linarith
  simp only [neg_mul, sum_sub_distrib, sum_neg_distrib, ← sum_mul, one] at h
  have := mul_le_mul_of_nonneg_right part (inv_pos.mpr hP).le
  rw [mul_inv_cancel₀ hP.ne'] at this
  linarith

/-- The dyadic inequalities imply the original lower constant. -/
theorem lowerOfSplit (r : ℕ) (D P : ℝ) (hD : 0 < D) (hP : 0 < P)
    (d : ℕ → ℝ) (start : -log P ≤ d 0)
    (first : 2*d 0 ≤ d 1 + (log D + r * log (2*π*exp 1))/2)
    (split : ∀ j : ℕ, 1 ≤ j → 2*d j ≤ d (j+1) + (log D + r * log (2*π*exp 1))/2 +
      j*(r * log 2 / 2) - r * log (3/2) / 2)
    (tail : Tendsto (fun j : ℕ => d j / 2^j) atTop (𝓝 0)) :
    1 / (√(4 * π * exp 1))^r / √D ≤ P := by
  have h := telescope d _ _ _ first split tail
  have hn : 0 ≤ (r : ℝ) * log (3/2) := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  apply (log_le_log_iff (by positivity) hP).mp
  rw [log_div (by positivity) (by positivity), log_div one_ne_zero (by positivity),
      log_one, log_pow, log_sqrt (by positivity), log_sqrt hD.le,
      show 4 * π * exp 1 = 2*(2 * π * exp 1) by ring,
      log_mul (by norm_num) (by positivity)]
  linarith

/-- Scalar comparison with the two geometric tails. a,b are the two
one-sided first moments multiplied by the central mass p. -/
theorem geometricComparison (p L R a b V : ℝ)
    (hp : 0 < p) (hl : 0 ≤ L) (hr : 0 ≤ R) (tot : p + L + R = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ L*(p+L)) (hb' : b ≤ R*(p+R))
    (moment : p^2*V ≤ (p+2*L)*a + (p+2*R)*b - (a-b)^2) :
    p^2*V ≤ 1-p-2*L*R := by
  have al : a ≤ L := ha'.trans (by nlinarith)
  have br : b ≤ R := hb'.trans (by nlinarith)
  have h₁ : 0 ≤ (L*(p+L)-a)*(p+2*L-L*(p+L)-a+2*b) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h₂ : 0 ≤ (R*(p+R)-b)*(p+2*R-R*(p+R)-b+2*L*(p+L)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have id : (p+2*L)*(L*(p+L)) + (p+2*R)*(R*(p+R)) -
      (L*(p+L)-R*(p+R))^2 = 1-p-2*L*R := by
    rw [show p = 1-L-R by linarith]; ring
  linarith

theorem upperNoise (r : ℕ) (P Q D α : ℝ) (hD : 0 < D)
    (hα : 9/10 ≤ α) (event : α^r * P ≤ Q)
    (base : D * Q^2 ≤ exp r) : P ≤ 2^r / √D := by
  have ha : 0 < α := by linarith
  have b : exp 1 ≤ (α*2)^2 := by nlinarith [exp_one_lt_d9]
  have c := pow_le_pow_left₀ (exp_pos _).le b r
  rw [← exp_nat_mul, mul_one, pow_right_comm, mul_pow] at c
  have a : (Q * √D)^2 ≤ (α^r * 2^r)^2 := by
    rw [mul_pow, sq_sqrt hD.le, mul_comm]
    exact base.trans c
  have e : Q * √D ≤ α^r * 2^r := le_of_sq_le_sq a (by positivity)
  apply (le_div_iff₀ (sqrt_pos.2 hD)).2
  apply le_of_mul_le_mul_left _ (pow_pos ha r)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right event (sqrt_nonneg _)).trans e

/-- Check the high-inclusion induction step before noise is added. -/
theorem contract (k : ℕ) (P Q v D E h : ℝ)
    (hD : 0 < D) (hh : 1/2 < h) (link : v * E = h * D)
    (hE : 0 ≤ E) (peel : v * P^2 ≤ Q^2) (ih : E * Q^2 ≤ exp k) :
    D * P^2 ≤ exp (↑(k+1) : ℝ) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have e := mul_le_mul_of_nonneg_left peel hE
  rw [← mul_assoc, mul_comm E v, link] at e
  rw [Nat.cast_succ, exp_add]
  nlinarith [mul_le_mul_of_nonneg_right hh.le (show 0 ≤ D * P^2 by positivity),
    mul_le_mul_of_nonneg_left he (exp_pos k).le]

/-- A determinant cancellation used in the Jensen corollary. -/
theorem cancel (r : ℕ) (G L F D C : ℝ)
    (upper : L ≤ G - log D / 2 + r * log 2)
    (lower : G - log D / 2 - r * log C / 2 ≤ F) :
    L ≤ F + r * (log 2 + log C / 2) := by linarith

section Tails

/-- Sum over positive ordered pairs with total at most N. -/
theorem triangle (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range N, ∑ i ∈ range k, f (i+1) (k-i)) =
    ∑ i ∈ range N, ∑ j ∈ range (N-1-i), f (i+1) (j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => ∑ j ∈ range (N+1-1-i), f (i+1) (j+1))]
    simp only [Nat.add_sub_cancel, tsub_self, range_zero, sum_empty, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    conv => rhs; rw [show N-i = (N-1-i)+1 by omega, sum_range_succ]
    rw [show N-1-i+1 = N-i by omega]

theorem triangularBound (N : ℕ) (w f : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i)
    (lc : ∀ i j, f 0 * f (i+j) ≤ f i * f j) :
    (∑ k ∈ range N, (∑ i ∈ range k, w (i+1)) * (f 0 * f (k+1))) ≤
      (∑ i ∈ range N, w (i+1)*f (i+1)) * ∑ j ∈ range N, f (j+1) := by
  calc
    _ ≤ ∑ k ∈ range N, ∑ i ∈ range k, w (i+1)*f (i+1)*f (k-i) := by
      apply sum_le_sum
      intro k _
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      rw [mul_assoc (w _) (f _), show k+1 = i+1+(k-i) by omega]
      exact mul_le_mul_of_nonneg_left (lc _ _) (hw _)
    _ ≤ _ := by
      rw [triangle N (fun a b => w a * f a * f b), sum_mul]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun j _ _ => mul_nonneg (mul_nonneg (hw _) (hf _)) (hf _)

def tailMass (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range N, f (i+1)
def firstMoment (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range N, (i+1:ℝ)*f (i+1)
def secondMoment (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range N, (i+1:ℝ)^2*f (i+1)

theorem moments (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (lc : ∀ i j, f 0 * f (i+j) ≤ f i * f j) :
    f 0 * firstMoment N f ≤ tailMass N f * (f 0 + tailMass N f) ∧
    f 0 * secondMoment N f ≤ (f 0 + 2*tailMass N f) * firstMoment N f := by
  have a := triangularBound N (fun _ => 1) f (by simp) hf lc
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at a
  have b := triangularBound N (fun i => 2*i) f (by intros; positivity) hf lc
  have e (k : ℕ) : ∑ i ∈ range k, 2*((i+1:ℕ):ℝ) = (k:ℝ)*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  simp only [e] at b
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc (2:ℝ), ← mul_sum] at b
  unfold firstMoment secondMoment tailMass
  constructor
  · rw [mul_add, mul_comm _ (f 0), ← sub_le_iff_le_add', ← mul_sub, ← sum_sub_distrib, mul_sum]
    convert a using 1
    apply sum_congr rfl
    intro i _
    ring
  · rw [add_mul, ← sub_le_iff_le_add', ← mul_sub, ← sum_sub_distrib, mul_sum]
    apply le_trans _ (show _ ≤ _ from b.trans (le_of_eq (by
      rw [mul_assoc 2, mul_comm (∑ i ∈ range N, ((i:ℝ)+1)*f (i+1)), ← mul_assoc])))
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    ring

theorem spread (f : ℕ → ℝ) (hn : ∀ k, 0 ≤ f k)
    (hp : ∀ k j, k ≤ j → 0 < f j → 0 < f k)
    (hl : ∀ k, f k * f (k+2) ≤ (f (k+1))^2) (i j : ℕ) :
    f 0 * f (i+j) ≤ f i * f j := by
  have shift (k l : ℕ) : f k * f (k+l+1) ≤ f (k+1) * f (k+l) := by
    induction l with
    | zero => simp [mul_comm]
    | succ l ih =>
      by_cases h : 0 < f (k+l+1+1)
      · apply le_of_mul_le_mul_left _ (hp (k+l) _ (by omega) h)
        have a := mul_le_mul_of_nonneg_left (hl (k+l)) (hn k)
        have b := mul_le_mul_of_nonneg_right ih (hn (k+l+1))
        rw [show k+l.succ = k+l+1 by omega]
        rw [show k+l+2 = k+l+1+1 by omega] at a
        linarith
      · rw [show k+l.succ+1 = k+l+1+1 by omega,
            le_antisymm (not_lt.mp h) (hn _), mul_zero]
        exact mul_nonneg (hn _) (hn _)
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h : 0 < f (i.succ+j)
    · apply le_of_mul_le_mul_left _ (hp i _ (by omega) h)
      rw [show i.succ+j = i+j+1 by omega]
      linarith [mul_le_mul_of_nonneg_left (shift i j) (hn 0),
        mul_le_mul_of_nonneg_right ih (hn (i+1))]
    · rw [le_antisymm (not_lt.mp h) (hn _), mul_zero]
      exact mul_nonneg (hn _) (hn _)

/-- The tails list masses at distances 0,1,...,N on either side of the atom. -/
theorem atom (N : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hpf : ∀ k j, k ≤ j → 0 < f j → 0 < f k)
    (hpg : ∀ k j, k ≤ j → 0 < g j → 0 < g k)
    (lf : ∀ k, f k * f (k+2) ≤ (f (k+1))^2)
    (lg : ∀ k, g k * g (k+2) ≤ (g (k+1))^2)
    (same : g 0 = f 0) (pos : 0 < f 0)
    (tot : f 0 + tailMass N f + tailMass N g = 1) :
    (f 0)^2 * (secondMoment N f + secondMoment N g -
      (firstMoment N f - firstMoment N g)^2) ≤ 1 - f 0 - 2 * tailMass N f * tailMass N g := by
  obtain ⟨a,b⟩ := moments N f hf (spread f hf hpf lf)
  obtain ⟨c,d⟩ := moments N g hg (spread g hg hpg lg)
  rw [same] at c d
  have nn (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
      0 ≤ tailMass N u ∧ 0 ≤ f 0 * firstMoment N u :=
    ⟨sum_nonneg (fun i _ => hu _), mul_nonneg pos.le
      (sum_nonneg (fun i _ => mul_nonneg (by positivity) (hu _)))⟩
  apply geometricComparison _ _ _ _ _ _ pos (nn f hf).1 (nn g hg).1 tot
    (nn f hf).2 (nn g hg).2 a c
  linarith [mul_le_mul_of_nonneg_left b pos.le, mul_le_mul_of_nonneg_left d pos.le]

end Tails
end Mass
