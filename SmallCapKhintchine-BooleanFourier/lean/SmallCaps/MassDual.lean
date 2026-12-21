import SmallCaps.GridSharp

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-! A sharp fourth-power inequality for the direction at an even atom. -/
theorem cubic_coord (w : Vec n) (i : Fin n) :
    w i*coeff (fun x => (lin w x)^3) i = 3*(w i)^2*normSq w - 2*w i^4 := by
  have hi (x : Cube n) :
      (lin w x)^3*X x i+(lin w (flip i x))^3*X (flip i x) i =
        3*w i*(lin w x^2+lin w (flip i x)^2)-4*w i^3 := by
    rw [X_flip,show lin w (flip i x) = lin w x-2*w i*X x i by linarith only [flip_lin w i x]]
    cases h : x i <;> simp [X,h] <;> ring
  have hh := E_pair i (fun x => lin w x^3*X x i)
  simp_rw [hi,E_sub,E_const,E_mul,← E_pair i (fun x => lin w x^2),mean_square] at hh
  unfold coeff
  linarith only [congrArg (fun y => w i*y) hh]

theorem mean_four_eq (w : Vec n) :
    E (fun x => lin w x^4) = 3*(normSq w)^2-2*fourth w := by
  simp_rw [show ∀ z : ℝ, z^4=z^3*z from fun _ => pow_succ _ _,support_identity,cubic_coord]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,← normSq]
  unfold fourth
  ring

theorem moment_interpolation (w : Vec n) :
    normSq w^3 ≤ moment w^2*E (fun x => lin w x^4) := by
  have hs : 0 ≤ normSq w := by unfold normSq; positivity
  have hm := moment_positive w
  rcases hm.eq_or_lt with hz|hp
  · have hd := E_zero (f := fun x => |lin w x|) (fun _ => abs_nonneg _) hz.symm
    have he : normSq w=0 := by
      rw [← mean_square]
      simp_rw [fun x => abs_eq_zero.mp (hd x),zero_pow (by decide : 2≠0),E_const]
    rw [he,← hz]
    norm_num
  have ha (x : Cube n) :
      3*normSq w^2*moment w*lin w x^2 ≤
        moment w^3*lin w x^4+2*normSq w^3*|lin w x| := by
    generalize lin w x = y
    have hu : 0 ≤ |y| *(moment w*|y|-normSq w)^2*(moment w*|y|+2*normSq w) := by positivity
    have he : |y|^4=y^4 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
    linarith only [hu,congrArg (fun v => moment w^3*v) he,
      congrArg (fun v => 3*normSq w^2*moment w*v) (sq_abs y)]
  have h1 := E_le ha
  rw [E_mul,mean_square,E_add,E_mul,E_mul] at h1
  change _ ≤ _ + 2*normSq w^3*moment w at h1
  apply le_of_mul_le_mul_left _ hp
  linarith only [h1]

theorem fourth_dual (w : Vec n) : fourth w ≤ 2*moment w^4 := by
  have h := moment_interpolation w
  rw [mean_four_eq] at h
  have hs : 0 ≤ normSq w := by unfold normSq; positivity
  rcases (moment_positive w).eq_or_lt with hz|hp
  · have hd := E_zero (f := fun x => |lin w x|) (fun _ => abs_nonneg _) hz.symm
    have hw (i : Fin n) : w i=0 := by
      rw [← coeff_lin w i,coeff]
      simp_rw [fun x => abs_eq_zero.mp (hd x),zero_mul,E_const]
    simp [fourth,hw,← hz]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have hg : 0 ≤ (normSq w-2*moment w^2)^2*(normSq w+moment w^2) := by positivity
  linarith only [h,hg]

end SmallCaps.Grid

