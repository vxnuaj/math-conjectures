import SmallCaps.GridCut
import SmallCaps.Slices

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem coeff_lin (w : Vec n) (i : Fin n) : coeff (lin w) i = w i := by
  have h := E_pair i (fun x => lin w x*X x i)
  have he (x : Cube n) : lin w x*X x i+lin w (flip i x)*X (flip i x) i = 2*w i := by
    rw [X_flip,mul_neg,← sub_eq_add_neg,← sub_mul,flip_lin,mul_assoc (2*w i),← sq,
      show X x i^2=1 by simp [X],mul_one]
  simp_rw [he,E_const] at h
  unfold coeff
  linarith only [h]

theorem mean_square (w : Vec n) : E (fun x => lin w x^2)=normSq w := by
  simp_rw [sq,support_identity,coeff_lin,normSq,sq]

theorem fourth_coord (w : Vec n) (i : Fin n) :
    w i*coeff (fun x => (lin w x)^3) i ≤ 3*(w i)^2*normSq w := by
  have hi (x : Cube n) : flip i (flip i x)=x := by
    funext j
    by_cases h : j=i <;> simp [flip,h]
  have hh := exchange_moment (fun _ => 1) (lin w) (fun _ => zero_le_one)
    (flip i) hi (fun _ => rfl) (w i) (fun x => by
      rw [flip_lin,mul_pow,mul_pow,show X x i ^ 2 = 1 by simp [X]]
      norm_num)
  simp only [one_mul,mean_square,flip_lin] at hh
  simp_rw [show ∀ x : Cube n, (lin w x)^3*(2*w i*X x i)=2*w i*((lin w x)^3*X x i)
    by intros; ring,E_mul] at hh
  unfold coeff
  linarith only [hh]

theorem mean_four (w : Vec n) : E (fun x => lin w x^4) ≤ 3*(normSq w)^2 := by
  simp_rw [show ∀ z : ℝ, z^4=z^3*z from fun _ => pow_succ _ _,support_identity]
  apply le_trans (sum_le_sum (fun i _ => fourth_coord w i))
  rw [← sum_mul,← mul_sum,← normSq,sq,mul_assoc]

theorem moment_hi (hw : normSq w ≤ 1) : moment w ≤ 1 := by
  have h : 2*moment w ≤ normSq w+1 := by
    rw [moment,← E_mul,← mean_square,← E_const n 1,← E_add]
    exact E_le fun x => by linarith only [sq_nonneg (|lin w x|-1),sq_abs (lin w x)]
  linarith only [hw,h]

theorem moment_lo (hw : normSq w = 1) : 9/16 ≤ moment w := by
  have h : 12*normSq w ≤ E (fun x => lin w x^4)+16*moment w := by
    rw [← mean_square,← E_mul,moment,← E_mul,← E_add]
    apply E_le
    intro x
    have h1 : 0 ≤ |lin w x| *(|lin w x|-2)^2*(|lin w x|+4) := by positivity
    have he : |lin w x|^4=lin w x^4 := by
      rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
    linarith only [h1,he,sq_abs (lin w x)]
  have h4 := mean_four w
  rw [hw] at h h4
  linarith only [h,h4]

end SmallCaps.Grid

