import SmallCaps.MassRecipe

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

variable {d : ℝ}

def rho (k j l : ℕ) (d : ℝ) :=
  projection (trial k j l d) (walkVec k j l)/space k j l d

def motion (k j l : ℕ) (d : ℝ) := sigma (trial k j l d) (walkVec k j l)

def direction (k j l : ℕ) (d : ℝ) := dir (trial k j l d) (walkVec k j l)

theorem Recipe.size_pos (h : Recipe x k j l r d) : 0 < size (walkVec k j l) := by
  have hj := h.count
  have hl : 0 < l := by have := h.base; omega
  rw [walkVec,mix_size]
  positivity

theorem Recipe.abs (h : Recipe x k j l r d) (i : Fin (j+filler k j l)) :
    |trial k j l d i| = space k j l d *
      (coeffs (walkVec k j l) i + d*ripple j (filler k j l) i) := by
  have he := h.heavy
  have hs := h.positive
  simp only [trial,blockVec,mix,coeffs,walkVec,ripple]
  split <;> simp [abs_of_pos he,abs_of_pos hs,abs_mul]

theorem ripple_norm (j m : ℕ) : normSq (ripple j m)=j := by
  rw [ripple,normSq,mix_sum j m (fun x : ℝ => x^2) 1 0]
  simp

theorem ripple_pair (k j l : ℕ) :
    ∑ i, coeffs (walkVec k j l) i*ripple j (filler k j l) i=j*(l:ℝ) := by
  rw [Fin.sum_univ_add]
  simp [coeffs,walkVec,mix,ripple]

theorem Recipe.error_sq (h : Recipe x k j l r d) :
    phaseErrorSq (trial k j l d) (space k j l d) (lift (walkVec k j l))=j*d^2 := by
  have hs := h.positive
  have he (i : Fin (j+filler k j l)) :
      |trial k j l d i|-space k j l d*(lift (walkVec k j l) i:ℝ) =
        (space k j l d*d)*ripple j (filler k j l) i := by
    rw [h.abs i,show (lift (walkVec k j l) i:ℝ)=coeffs (walkVec k j l) i by simp [lift,coeffs]]
    ring
  simp_rw [phaseErrorSq,he,mul_pow,← mul_sum]
  rw [← normSq,ripple_norm]
  field_simp

theorem Recipe.ratio (h : Recipe x k j l r d) :
    rho k j l d=1+d*(j*(l:ℝ))/center k j l := by
  have hs := h.positive
  have ht : 0 < center k j l := by rw [← walk_size k j h.base]; exact_mod_cast h.size_pos
  have he (i : Fin (j+filler k j l)) :
      coeffs (walkVec k j l) i*|trial k j l d i| =
      space k j l d*(coeffs (walkVec k j l) i^2 +
        d*(coeffs (walkVec k j l) i*ripple j (filler k j l) i)) := by
    rw [h.abs i]; ring
  simp_rw [rho,projection,he,← mul_sum,sum_add_distrib,← mul_sum,ripple_pair]
  rw [← normSq,size_norm,walk_size k j h.base]
  field_simp

theorem Recipe.move_sq (h : Recipe x k j l r d) (hp : 0 < rho k j l d) :
    motion k j l d^2 ≤ j*d^2/rho k j l d^2 := by
  have hs := h.positive
  have he := fit_error h.size_pos hs (trial k j l d)
  rw [h.error_sq] at he
  have ht : (length (trial k j l d) (walkVec k j l)/space k j l d)^2 ≤ j*d^2 :=
    (le_add_of_nonneg_left (by positivity)).trans he.ge
  have hr : 0 < projection (trial k j l d) (walkVec k j l) := by
    simpa only [rho,div_mul_cancel₀ _ hs.ne'] using mul_pos hp hs
  rw [le_div_iff₀ (by positivity),← mul_pow,motion,sigma,rho,div_mul_div_cancel₀ hr.ne']
  exact ht

theorem Recipe.move (h : Recipe x k j l r d) (hp : 0 < rho k j l d) :
    motion k j l d ≤ √(j:ℝ)*|d|/rho k j l d := by
  apply (pow_le_pow_iff_left₀ (sigma_nn _ _) (by positivity) (show (2:ℕ)≠0 by decide)).mp
  rw [div_pow,mul_pow,sq_sqrt (by positivity),sq_abs]
  exact h.move_sq hp


theorem moment_sq_bound (A : Vec n) : moment A ≤ √(normSq A) := by
  have he : (moment A)^2 ≤ normSq A := by
    have hh := E_le (n:=n) (f:=fun x => 2*moment A*|lin A x|)
      (g:=fun x => lin A x^2+moment A^2) (fun x => by
        linarith only [sq_nonneg (|lin A x|-moment A),sq_abs (lin A x)])
    rw [E_mul,E_add,mean_square,E_const] at hh
    change 2*moment A*moment A ≤ _ at hh
    linarith only [hh]
  exact le_sqrt_of_sq_le he

theorem Recipe.decompose (h : Recipe x k j l r d) (hp : 0 < rho k j l d)
    (i : Fin (j+filler k j l)) :
    rho k j l d*motion k j l d*direction k j l d i =
      d*ripple j (filler k j l) i + (1-rho k j l d)*coeffs (walkVec k j l) i := by
  have hs := h.positive
  have hr : 0 < projection (trial k j l d) (walkVec k j l) := by
    simpa only [rho,div_mul_cancel₀ _ hs.ne'] using mul_pos hp hs
  have he := projection_eq hr i
  rw [h.abs i,addRow] at he
  unfold rho motion direction
  field_simp
  linarith only [he]

theorem Recipe.directed (h : Recipe x k 2 l r d) (hp : 0 < rho k 2 l d) :
    motion k 2 l d*moment (direction k 2 l d) ≤
      |d| *(1+2*l/√(center k 2 l))/rho k 2 l d := by
  have hc : 0 < center k 2 l := by rw [← walk_size k 2 h.base]; exact_mod_cast h.size_pos
  have hn : 0 ≤ motion k 2 l d := sigma_nn _ _
  have hb := moment_sq_bound (coeffs (walkVec k 2 l))
  rw [size_norm,walk_size k 2 h.base] at hb
  have ht :
      rho k 2 l d*motion k 2 l d*moment (direction k 2 l d) ≤
        |d| *moment (ripple 2 (filler k 2 l))+
        |1-rho k 2 l d| *moment (coeffs (walkVec k 2 l)) := by
    rw [moment,moment,moment,← E_mul,← E_mul,← E_mul,← E_add]
    apply E_le
    intro X'
    rw [← abs_of_nonneg (mul_nonneg hp.le hn),← abs_mul,← abs_mul,← abs_mul]
    have he : rho k 2 l d*motion k 2 l d*lin (direction k 2 l d) X' =
        d*lin (ripple 2 (filler k 2 l)) X'+(1-rho k 2 l d)*lin (coeffs (walkVec k 2 l)) X' := by
      simp only [lin,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc,h.decompose hp]
      ring
    rw [he]
    exact abs_add_le _ _
  rw [ripple_moment] at ht
  rw [le_div_iff₀ hp,mul_comm _ (rho _ _ _ _),← mul_assoc]
  apply (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))).trans
  have he : |1-rho k 2 l d| = |d| *(2*l)/center k 2 l := by
    rw [h.ratio,← sub_sub,sub_self,zero_sub,abs_neg,abs_div,abs_mul,abs_of_pos hc]
    push_cast
    rw [abs_of_nonneg (show 0 ≤ 2*(l:ℝ) by positivity)]
  rw [he]
  have hi := sqrt_pos.mpr hc
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun v => |d| *2*(l:ℝ)*v) (sq_sqrt hc.le)]

end SmallCaps.Grid

