import LineBound
noncomputable section
open Finset Polynomial
open scoped Polynomial
namespace Mass.Stable
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {S : Finset α} {D : α → ι → ℕ}
  {w : α → ℝ} {z : ι → ℂ} {h : ℕ}

theorem regCompare (ht : total S D h) (hs : stable S D w)
    (hu : upper z) (j : ι) (k : ℕ)
    (bad : (uni S D (fun x => (w x : ℂ)) z j).coeff k = 0) :
    (uni S D (fun x => (w x : ℂ)) (fun _ => Complex.I) j).coeff k = 0 := by
  let P := fun v : ι → ℂ => uni S D (fun x => (w x : ℂ)) v j
  let a := fun _ : ι => Complex.I
  obtain ⟨δ,pos,hd⟩ := disk hu
  have cmp (s : ℝ) (hs' : 0 < s) :
      ‖reg k s (P a)‖ ≤ (1+δ⁻¹)^h * ‖reg k s (P z)‖ := by
    let W := fun x => (w x:ℂ)*reg k s (X^D x j)
    have eq (t) : (linePoly S D W j z).eval t = reg k s (P (toI z t)) :=
      lineEval S D (fun x => (w x : ℂ)) j z k s t
    have hn (t : ℂ) (st : ‖t‖ < δ) : (linePoly S D W j z).eval t ≠ 0 := by
      rw [eq]
      exact regNonzero _ hs' (stableClean hs (hd t st) j)
    have m := diskBound pos hn (lineDegree ht W j z)
    rw [eq,eq,show toI z 1 = a by ext1 i; simp [toI,a],
      show toI z 0 = z by ext1 i; simp [toI]] at m
    exact m
  have limit : ‖reg k 0 (P a)‖ ≤ (1+δ⁻¹)^h * ‖reg k 0 (P z)‖ :=
    ContinuousWithinAt.closure_le (s := Set.Ioi (0:ℝ)) (by rw [closure_Ioi]; exact Set.self_mem_Ici)
      (regContinuous k (P a)).norm.continuousWithinAt
      (continuous_const.mul (regContinuous k (P z)).norm).continuousWithinAt cmp
  change (P z).coeff k = 0 at bad
  rw [regZero,regZero,bad,mul_zero,norm_zero,mul_zero] at limit
  exact (mul_eq_zero.mp (norm_le_zero_iff.mp limit)).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

omit [DecidableEq ι] in
theorem allI (ht : total S D h) (ne : S.Nonempty) (hw : ∀ x ∈ S, 0 < w x) :
    form S D (fun x => (w x : ℂ)) (fun _ => Complex.I) ≠ 0 := by
  have pos := formPos ne hw (z := fun _ => 1) (fun _ => one_pos) D
  have eq := formHomog ht (fun x => (w x : ℂ)) (fun _ => (1:ℂ)) Complex.I
  simp only [mul_one] at eq
  rw [eq]
  refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
  simpa [form,powers] using Complex.ofReal_ne_zero.mpr pos.ne'

/-- Extracting a nonempty level preserves stability. The regularizer prevents
an exceptional degree drop before taking the limit along a complex line. -/
theorem extract (ht : total S D h) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    {j : ι} {k : ℕ} (ne : (level S D j k).Nonempty) :
    stable (level S D j k) D w := by
  intro z hu bad
  rw [← coeffUni] at bad
  have h0 := (mul_eq_zero.mp bad).resolve_right (pow_ne_zero k (upperNe hu j))
  have h1 := regCompare ht hs hu j k h0
  have hh : total (level S D j k) D h := fun x hx => ht x (mem_filter.mp hx).1
  apply allI hh ne (fun x hx => hw x (mem_filter.mp hx).1)
  rw [← coeffUni,h1,zero_mul]
end Mass.Stable
