import SmallCaps.MassUniform

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem Anchor.odd_match (ha : Anchor true xₙ yₙ sₙ kₙ F) :
    Matches F (fun i => oddCost*sₙ i^4) (fun i => nearLaw true (xₙ i) (kₙ i)) := by
  have hh : ∀ᶠ i in F, (gain true (xₙ i)*(xₙ i-kₙ i))^2=sₙ i^10 := by
    filter_upwards [ha.equation,ha.error,ha.top.eventually (eventually_ge_atTop 0)]
      with i hi he hx
    simp only [if_true,← he,sq_abs] at hi
    rw [gain,if_pos rfl,mul_pow,sq_sqrt hx,hi]
  constructor
  · filter_upwards [ha.top.eventually (eventually_ge_atTop 1),
      ha.grow.eventually (eventually_gt_atTop 20),hh,ha.err] with i hx hs he hd
    have hp : 0 < sₙ i := by linarith only [hs]
    apply le_min _ (odd_boundary_lower hp he)
    apply le_trans _ (tied_control hx hd.1 true)
    have hi : |gain true (xₙ i)*(xₙ i-kₙ i)|=sₙ i^5 := by
      rw [← sqrt_sq_eq_abs,he,show sₙ i^10=(sₙ i^5)^2 by ring,sqrt_sq (by positivity)]
    rw [hi]
    linarith only [mul_le_mul_of_nonneg_right oddCost_small (show 0 ≤ sₙ i^4 by positivity),
      mul_le_mul_of_nonneg_right hs.le (show 0 ≤ sₙ i^4 by positivity)]
  intro c hc
  filter_upwards [odd_boundary_upper ha.grow hh hc] with i hi
  exact min_le_of_right_le hi

theorem Offset.front_match (ha : Offset false xₙ yₙ sₙ F)
    (he : ∀ᶠ i in F, xₙ i-kₙ i=yₙ i) :
    Matches F (fun i => 4/3*sₙ i^4) (fun i => nearLaw false (xₙ i) (kₙ i)) := by
  have hh : ∀ᶠ i in F, gain false (xₙ i)*(xₙ i-kₙ i)=sₙ i^8 := by
    filter_upwards [ha.equation,he] with i hi hl
    rw [hl]; exact hi
  constructor
  · filter_upwards [ha.top.eventually (eventually_ge_atTop 1),
      ha.grow.eventually (eventually_gt_atTop 20),hh,he,ha.width] with i hx hs hi hl hd
    rw [nearLaw,hi]
    have hp : 0 < sₙ i := by linarith only [hs]
    apply le_min _ (positive_boundary_lower _)
    have hu : |xₙ i-kₙ i| ≤ 2 := by rw [hl,abs_of_pos hd.1]; exact hd.2
    apply le_trans _ (tied_control hx hu false)
    rw [hi,abs_of_pos (by positivity : 0 < sₙ i^8)]
    have hh' : 20 ≤ sₙ i^4 := hs.le.trans (le_self_pow₀ (by linarith only [hs]) (by decide))
    linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ sₙ i^4 by positivity),
      show 0 ≤ sₙ i^4 by positivity]
  intro c hc
  filter_upwards [positive_boundary_upper ha.grow hc,hh] with i hi he'
  rw [nearLaw,he']
  exact min_le_of_right_le hi

theorem Offset.back_match (ha : Offset false xₙ yₙ sₙ F)
    (he : ∀ᶠ i in F, xₙ i-kₙ i= -yₙ i) :
    Matches F (fun i => evenCost*sₙ i^5) (fun i => nearLaw false (xₙ i) (kₙ i)) := by
  have hh : ∀ᶠ i in F, gain false (xₙ i)*(xₙ i-kₙ i)= -(sₙ i^8) := by
    filter_upwards [ha.equation,he] with i hi hl
    rw [hl,mul_neg]; exact congrArg Neg.neg (show xₙ i*yₙ i=sₙ i^8 from hi)
  constructor
  · filter_upwards [ha.top.eventually (eventually_ge_atTop 1),
      ha.grow.eventually (eventually_gt_atTop 20),hh,he,ha.width] with i hx hs hi hl hd
    rw [nearLaw,hi]
    have hp : 0 < sₙ i := by linarith only [hs]
    apply le_min _ (negative_boundary_lower hp)
    have hu : |xₙ i-kₙ i| ≤ 2 := by rw [hl,abs_neg,abs_of_pos hd.1]; exact hd.2
    apply le_trans _ (tied_control hx hu false)
    rw [hi,abs_neg,abs_of_pos (by positivity : 0 < sₙ i^8)]
    have hh' : 20 ≤ sₙ i^3 := hs.le.trans (le_self_pow₀ (by linarith only [hs]) (by decide))
    linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ sₙ i^5 by positivity),
      mul_le_mul_of_nonneg_right evenCost_small (show 0 ≤ sₙ i^5 by positivity)]
  intro c hc
  filter_upwards [negative_boundary_upper ha.grow hc,hh] with i hi he'
  rw [nearLaw,he']
  exact min_le_of_right_le hi

end SmallCaps.Grid

