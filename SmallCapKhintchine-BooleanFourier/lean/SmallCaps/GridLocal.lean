import SmallCaps.GridUnit

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

theorem moment_positive (w : Vec n) : 0 ≤ moment w := by unfold moment E; positivity

theorem response_bound (o : Bool) (β : Fin n → ℕ) (hw : normSq w ≤ 1) (ha : 0 ≤ a) :
    |c₀*responseTerm o β a w| ≤ 1*scale o β a := by
  have hn := theta_nn β
  have h0 := moment_positive w
  rw [abs_mul,abs_of_pos c_bounds.2.2,one_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) c_bounds.2.1).trans
  cases o
  · change |theta β/12+a*moment w| ≤ theta β+a
    rw [abs_of_nonneg (by positivity)]
    linarith only [hn,mul_le_of_le_one_right ha (moment_hi hw)]
  change |theta β/12+a*0| ≤ theta β+a^2
  rw [mul_zero,add_zero,abs_of_nonneg (by positivity)]
  linarith only [hn,sq_nonneg a]

theorem Regime.mean_change [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (fun i => unitChange (bq i) (aₙ i) (W i)-
      c₀*(responseTerm o (bq i) (aₙ i) (W i)-aₙ i^2/2))
      =o[F] (fun i => scale o (bq i) (aₙ i)) := by
  have h := shrink_lim Hr.grow Hr.small
  have he := (((h.pow 2).div (h.const_add 1) (by norm_num)).mul (flat_lim Hr.grow Hr.par)).sub_const
    (c₀/2)
  rw [show (1:ℝ)^2/(1+1)*c₀-c₀/2=0 by ring] at he
  have hm : ∀ᶠ i in F, |c₀*responseTerm o (bq i) (aₙ i) (W i)| ≤ 1*scale o (bq i) (aₙ i) :=
    (Hr.unit.and Hr.nn).mono fun _ hi => response_bound _ _ hi.1 hi.2
  have hs : ∀ᶠ i in F, |aₙ i^2| ≤ 1*scale o (bq i) (aₙ i) := by
    filter_upwards [Hr.nn,Hr.small.eventually_le_const zero_lt_one] with i ha hb
    rw [abs_of_nonneg (sq_nonneg _),one_mul]
    exact scale_sq _ _ ha hb
  apply ((expanded h Hr.raw Hr.nonneg hm).sub (small_times he hs)).congr' _ EventuallyEq.rfl
  filter_upwards [Hr.pos] with i hi
  rw [unitChange_eq hi,Pi.div_apply]
  ring

/-- The two relative expansions at a parity lattice. The fourth-mass
calculation uses the squared perturbation independently of parity. -/
theorem local_expansion [F.IsCountablyGenerated] (Hr : Regime o bq aₙ W F) :
    (∀ᶠ i in F, normSq (unitRow (bq i) (aₙ i) (W i))=1) ∧
    ((fun i => size (bq i)*fourth (unitRow (bq i) (aₙ i) (W i))-1-theta (bq i))
      =o[F] (fun i => theta (bq i)+aₙ i^2)) ∧
    ((fun i => (size (bq i):ℝ)/c₀*(moment (unitRow (bq i) (aₙ i) (W i))-
      massUnit (size (bq i)))-(theta (bq i)/12-aₙ i^2/2+aₙ i*directional o (W i)))
      =o[F] (fun i => scale o (bq i) (aₙ i))) := by
  refine ⟨?_,Hr.q_change true,?_⟩
  · filter_upwards [Hr.pos,Hr.ortho,Hr.length] with i hi hh hn
    exact row_unit hi hh hn
  apply (Hr.mean_change.const_mul_left (1/c₀)).congr' _ EventuallyEq.rfl
  filter_upwards with i
  unfold unitChange responseTerm
  have hp := c_bounds.2.2
  field_simp
  ring

end SmallCaps.Grid

