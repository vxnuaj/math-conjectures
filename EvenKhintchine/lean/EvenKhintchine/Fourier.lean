import EvenKhintchine.Two
import EvenKhintchine.Transfer

noncomputable section
open Finset MeasureTheory
namespace EK
variable {n : ℕ}

def cf (a : Fin n → ℝ) (x : ℝ) := ∏ i, Real.cos (a i*x)

theorem characteristic (a : Fin n → ℝ) (x : ℝ) :
    ∑ b, Real.cos (value a b*x) = 2^n * cf a x := by
  induction n with
  | zero => simp [value, cf]
  | succ n ih =>
    let c := fun i : Fin n => a i.succ
    let e := Fin.consEquiv (n := n) (fun _ => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    have head (b : Bool) (v : Fin n → Bool) :
        value a (e (b,v)) = a 0 * sign b + value c v := by
      unfold value
      rw [Fin.sum_univ_succ]
      simp [e, Fin.consEquiv, c]
    have step (v : Fin n → Bool) :
        Real.cos (value a (e (true,v))*x) + Real.cos (value a (e (false,v))*x) =
          2 * Real.cos (a 0*x) * Real.cos (value c v*x) := by
      rw [head, head]
      simp [sign, add_mul, Real.cos_add]
      ring
    simp_rw [step]
    rw [← mul_sum, ih c, show cf a x = Real.cos (a 0*x) * cf c x from Fin.prod_univ_succ _,
      pow_succ]
    ring

def remCos (b x : ℝ) := Real.cos (b*x) - 1 + (b*x)^2/2

def kernel (a : Fin n → ℝ) (x : ℝ) := cf a x - 1 + x^2/2

theorem kernel_avg (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) (x : ℝ) :
    kernel a x = (∑ b, remCos (value a b) x) / 2^n := by
  have h : ∑ b, value a b ^ 2 = 2^n := by
    have hs := (second a).trans ha
    unfold moment at hs
    simp only [Real.rpow_two, sq_abs, div_eq_iff (show (2:ℝ)^n ≠ 0 by positivity), one_mul] at hs
    exact hs
  unfold kernel remCos
  simp only [sum_add_distrib, sum_sub_distrib, mul_pow, ← sum_div, ← sum_mul,
    characteristic, h]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- The intended positive measure is x^(-1-p) dx / I on the positive ray. -/
structure ScaleLaw (p : ℝ) (μ : Measure ℝ) : Prop where
  int : ∀ b, Integrable (remCos b) μ
  scale : ∀ b : ℝ, ∫ x, remCos b x ∂μ = |b| ^ p

variable {μ : Measure ℝ} {p : ℝ}

theorem kernel_identity (law : ScaleLaw p μ) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    Integrable (kernel a) μ ∧ (∫ x, kernel a x ∂μ) = moment a p := by
  rw [funext (kernel_avg a ha)]
  have hi : ∀ b ∈ (univ : Finset (Fin n → Bool)), Integrable (remCos (value a b)) μ :=
    fun b _ => law.int _
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp only [law.scale, moment]

def wave (s x : ℝ) := |Real.cos (x / Real.sqrt s)| ^ (s/2)
theorem even_cf (hn : Even n) (x : ℝ) : cf (flat n) x = wave n x ^ 2 := by
  unfold cf flat wave
  rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast (abs_nonneg _),
    show (n:ℝ)/2 * (↑(2:ℕ) : ℝ) = n by push_cast; ring, Real.rpow_natCast, hn.pow_abs]
  congr 2
  ring

theorem fourier (law : ScaleLaw p μ) (hn : Even n) (hn' : 0 < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i^2 = 1) :
    Integrable (fun x => wave n x ^ 2 - cf a x) μ ∧
    (∫ x, wave n x ^ 2 - cf a x ∂μ) = moment (flat n) p - moment a p := by
  obtain ⟨h1,h2⟩ := kernel_identity law _ (flat_unit hn')
  obtain ⟨h3,h4⟩ := kernel_identity law a ha
  have he : (fun x => wave n x ^ 2 - cf a x) = fun x => kernel (flat n) x - kernel a x := by
    ext x
    unfold kernel
    rw [even_cf hn]
    ring
  rw [he, integral_sub h1 h3,h2,h4]
  exact ⟨h1.sub h3,rfl⟩
end EK
