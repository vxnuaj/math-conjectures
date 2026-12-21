import SmallCaps.TiltedTail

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

open Slice

theorem tilt_line (a x : ℝ) :
    2*a*x^2-a^2*(1+x^2) ≤ 12*Tilt.loss x := by
  apply le_trans _ (tilt_cost x)
  have h := Tilt.variance_bound x
  unfold Tilt.variance at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x^2)
  linarith only [sq_nonneg (x^2-a*(1+x^2)),mul_le_mul_of_nonneg_left h (sq_nonneg x)]

theorem tax_line (s : Finset (Fin n)) (d : Vec n) (a : ℝ) :
    2*a*energy s d-a^2*(s.card+energy s d) ≤ 12*tax d := by
  have h := sum_le_sum (s:=s) (fun i _ => tilt_line a (d i))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => tilt_nn _)) (by norm_num)

def fee (η : ℝ) := η^4/60000

theorem fee_pos (hη : 0 < η) : 0 < fee η := by unfold fee; positivity

theorem heavy_tax (hk : (s.card:ℝ) ≤ 16*t^2) (ha : η^2/16 ≤ energy s d)
    (hd : normSq d = 1) :
    fee η*t^2 ≤ tax (fun i => t*d i) := by
  have h := tax_line s (fun i => t*d i) (η^2/272)
  rw [energy_tilt] at h
  have he : energy s d ≤ 1 := by linarith only [splits s d,hd,energy_nn sᶜ d]
  unfold fee
  linarith only [h,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ η^2*t^2),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ η^4*t^2),
    mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ η^4),
    mul_nonneg (by positivity : 0 ≤ η^4) (sq_nonneg t)]

theorem exp_call (hd : normSq d = 1) (ht : 1 ≤ t) :
    E (forward d t) ≤ exp (-(t^2/2)-tax (fun i => t*d i)) := by
  let w := fun i => t*d i
  have hp (x : Cube n) : forward d t x ≤ exp (-t^2)*exp (lin w x) := by
    unfold w forward
    rw [← exp_add,tilt_lin]
    apply max_le _ (exp_pos _).le
    rcases le_total (lin d x) t with h|h
    · exact (sub_nonpos.mpr h).trans (exp_pos _).le
    linarith only [le_mul_of_one_le_left (sub_nonneg.mpr h) ht,add_one_le_exp (-t^2+t*lin d x)]
  apply (E_le hp).trans
  rw [E_mul]
  apply (mul_le_mul_of_nonneg_left (exponent w) (exp_pos _).le).trans
  unfold w
  rw [← exp_add,tilt_norm,hd,exp_le_exp]
  linarith

theorem slab_le (d : Vec n) (s : Finset (Fin n)) (t : ℝ) :
    slab s 1 1 (forward d t) ≤ E (forward d t) := by
  apply E_le
  intro x
  split
  · exact le_rfl
  exact le_max_right _ _

theorem heavy_cost (hk : (s.card:ℝ) ≤ 16*t^2) (ha : η^2/16 ≤ energy s d)
    (hd : normSq d = 1) (ht : 1 ≤ t) :
    slab s 1 1 (forward d t) ≤ exp (-(t^2/2))*exp (-fee η*t^2) := by
  apply ((slab_le _ _ _).trans (exp_call hd ht)).trans
  rw [← exp_add,exp_le_exp]
  linarith only [heavy_tax hk ha hd]

theorem spike_rough (ho : Odd s.card) (hd : normSq d = 1) (ht : 1 ≤ t) :
    E (fun x => spill t (plain s x) (lin d x)) ≤ 6*exp (-(t^2/2)) := by
  have h := (slab_le d s t).trans (exp_call hd ht)
  have h₁ := exp_le_exp.mpr (sub_le_self (-(t^2/2)) (tax_nn (fun i => t*d i)))
  have h₂ := exp_le_exp.mpr (show -4*t^2 ≤ -(t^2/2) by linarith only [sq_nonneg t])
  linarith only [spill_sum ho hd ht,h,h₁,h₂]

end SmallCaps.RowSharp

