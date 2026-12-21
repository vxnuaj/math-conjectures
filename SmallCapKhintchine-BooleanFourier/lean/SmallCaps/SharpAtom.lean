import SmallCaps.VoteSharp
import SmallCaps.GridAverage

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Complex (I)
open QI

theorem tilt_cost (x : ℝ) : x^2*tanh x^2 ≤ 12*Tilt.loss x := by
  obtain ⟨h,h'⟩ := Tilt.scalar_bounds x
  linarith only [h,h']

theorem tilt_nn (x : ℝ) : 0 ≤ Tilt.loss x := by
  linarith only [tilt_cost x,mul_nonneg (sq_nonneg x) (sq_nonneg (tanh x))]

theorem factor (x y : ℝ) : ‖Complex.cosh ((x:ℂ)+y*I)‖ ≤
    exp (x^2/2-Tilt.loss x + Tilt.damping x y) := by
  rw [Tilt.factor_cosh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cosh_pos _),
    exp_add,Tilt.loss,sub_sub_cancel,exp_log (cosh_pos _)]
  exact mul_le_mul_of_nonneg_left (Tilt.factor_bound x y) (cosh_pos _).le

def tax (w : Vec n) := ∑ i, Tilt.loss (w i)

theorem tax_nn (w : Vec n) : 0 ≤ tax w := sum_nonneg fun _ _ => tilt_nn _

theorem product (w d : Vec n) (t : ℝ) :
    ‖mixed w d t‖ ≤ exp (normSq w/2-tax w + ∑ i, Tilt.damping (w i) (d i*t)) := by
  rw [mixed,norm_prod,normSq,tax,sum_div,← sum_sub_distrib,← sum_add_distrib,exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => factor _ _)

theorem transform (w d : Vec n) (t c : ℝ) :
    E (fun x => exp (lin w x)*cos (lin d x*t+c)) ≤ exp (normSq w/2-tax w + ∑ i, Tilt.damping (w i) (d i*t)) := by
  have he (x : Cube n) : exp (lin w x)*cos (lin d x*t+c) =
      (Tilt.rot c * Complex.exp ((lin w x:ℂ) + ↑(lin d x*t)*I)).re := by
    rw [Tilt.rot,← Complex.exp_add,Complex.exp_re]
    simp [add_comm]
  simp_rw [E,he,← Complex.re_sum,← mul_sum,mixed_sum]
  rw [mul_left_comm,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Tilt.rot_norm,one_mul]
  exact product _ _ _


theorem exponent (w : Vec n) : E (fun x => exp (lin w x)) ≤ exp (normSq w/2-tax w) := by
  simpa [Tilt.damping] using transform w w 0 0

theorem mixed_atom_at (w : Vec n) (s : Finset (Fin n)) (t J : ℝ) :
    E (fun x => exp (lin w x)*cos ((plain s x-J)*t)) ≤
      exp (normSq w/2-(s.card-(∑ i ∈ s, w i^2))*sin t^2/2) := by
  have h := transform w (part s (fun _ => 1)) t (-(J*t))
  simp only [← plain_eq,← sub_eq_add_neg,← sub_mul] at h
  apply h.trans
  have he (i : Fin n) :
      Tilt.damping (w i) (part s (fun _ => 1) i*t) =
        if i ∈ s then -(Tilt.variance (w i)*sin t^2/2) else 0 := by
    by_cases hi : i ∈ s <;> simp [part,Tilt.damping,hi]
  simp_rw [he]
  rw [sum_ite_mem,univ_inter,sum_neg_distrib,← sum_div,← sum_mul,exp_le_exp]
  have h₁ : ∑ i ∈ s, tanh (w i)^2 ≤ ∑ i ∈ s, w i^2 :=
    sum_le_sum (fun i _ => Tilt.tanh_le_square (w i))
  simp only [Tilt.variance,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [tax_nn w,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (sin t))]

theorem mixed_atom (w : Vec n) (s : Finset (Fin n)) (t : ℝ) :
    E (fun x => exp (lin w x)*cos ((plain s x-1)*t)) ≤
      exp (normSq w/2-(s.card-(∑ i ∈ s, w i^2))*sin t^2/2) := mixed_atom_at w s t 1

theorem atom_law_at (ho : Odd s.card) (w : Vec n) (p : ℤ) :
    Grid.Law (fun t => E (fun x => exp (lin w x)*cos ((plain s x-(2*(p:ℝ)+1))*t)))
      (Slice.slab s 1 (2*(p:ℝ)+1) (fun x => exp (lin w x))) := by
  apply Grid.Law.cube
  intro x
  simp only [one_mul]
  by_cases hx : plain s x=2*(p:ℝ)+1
  · simp only [hx,sub_self,zero_mul,cos_zero,mul_one,if_true]
    exact Grid.constant _
  obtain ⟨l,hl⟩ := block_parity s (fun _ => 1) x
  obtain ⟨j,hj⟩ := ho
  let i : ℤ := (l:ℤ)-j-1-p
  have hi : plain s x-(2*(p:ℝ)+1)=2*(i:ℝ) := by
    rw [Slice.plain_block,hl,hj]
    unfold i
    push_cast;ring
  have hn : i ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,mul_zero] at hi
    exact hx (sub_eq_zero.mp hi)
  simp only [if_neg hx,hi]
  simpa only [mul_zero] using (Grid.integer_cos i hn).mul (exp (lin w x))

theorem atom_law (ho : Odd s.card) (w : Vec n) :
    Grid.Law (fun t => E (fun x => exp (lin w x)*cos ((plain s x-1)*t)))
      (Slice.slab s 1 1 (fun x => exp (lin w x))) := by
  simpa using atom_law_at ho w 0

end SmallCaps.RowSharp
