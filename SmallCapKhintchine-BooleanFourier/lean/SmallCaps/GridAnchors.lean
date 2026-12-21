import SmallCaps.GridSlope

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

def gain2 (o : Bool) (k : ℕ) :=
  if o then (k:ℝ)*(k+2)/(k+1)^2 else ((k:ℝ)+1)^2/(k*(k+2))

theorem gain2_pos (o : Bool) (hk : 0 < k) : 0 < gain2 o k := by
  unfold gain2
  split <;> positivity

theorem j_step_nat (hk : 0 < k) :
    exp (2*(J (1/k)-J (1/((k:ℝ)+2))))=((k:ℝ)+1)^2/(k*(k+2)) := by
  have he : step (1/(k:ℝ)) = 1/((k:ℝ)+2) := by unfold step; field_simp
  rw [← he,j_step (by positivity),mul_div_cancel₀ _ (by norm_num),he,exp_log (by positivity)]
  field_simp
  ring

theorem curve_step (o : Bool) (hk : 0 < k) :
    curve o (1/((k+2:ℕ):ℝ))^2=curve o (1/k)^2*gain2 o k := by
  have he := j_step_nat hk
  have hh : exp (2*QI.sign o*(J (1/k)-J (1/((k:ℝ)+2))))=gain2 o k := by
    cases o
    · simpa [QI.sign,gain2] using he
    rw [QI.sign,if_pos rfl,mul_neg,mul_one,neg_mul,exp_neg,he,inv_div]
    rfl
  push_cast
  rw [curve,curve,← hh,mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add]
  push_cast
  congr 2
  ring

theorem parity_add (hp : QI.parity o k) (m : ℕ) : QI.parity o (k+2*m) := by
  cases o
  · exact (show Even k from hp).add (even_two_mul m)
  exact (show Odd k from hp).add_even (even_two_mul m)

theorem walk_step (hp : QI.parity o k) (hk : 0 < k) :
    massUnit (k+2)^2=massUnit k^2*gain2 o k := by
  have hp' : QI.parity o (k+2) := by simpa using parity_add hp 1
  rw [massUnit,massUnit,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    flat_wall hp',flat_wall hp,show k+2+rise o=k+rise o+2 by omega,wall_step]
  cases o <;> simp only [gain2,rise,if_true,Bool.false_eq_true,if_false] <;>
    push_cast <;> field_simp <;> ring

theorem anchor_ratio (hp : QI.parity o k) (hk : 0 < k) (m : ℕ) :
    massUnit (k+2*m)^2*curve o (1/k)^2=massUnit k^2*curve o (1/(k+2*(m:ℝ)))^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k+2*m.succ=k+2*m+2 by omega,walk_step (parity_add hp m) (by omega),
      mul_right_comm,ih,show (k:ℝ)+2*(m.succ:ℝ)=((k+2*m+2:ℕ):ℝ) by push_cast; ring,
      curve_step o (by omega)]
    push_cast
    ring

theorem anchor (hp : QI.parity o k) (hk : 0 < k) :
    curve o (1/k)=massUnit k := by
  have ht : Tendsto (fun m : ℕ => k+2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ k+2*m by omega) tendsto_id
  have he : Tendsto (fun m : ℕ => 1/((k:ℝ)+2*m)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h1 := ((flat_lim ht (Eventually.of_forall (parity_add hp))).pow 2).mul_const
    (curve o (1/k)^2)
  have h2 := ((curve_lim o he (Eventually.of_forall fun _ => by positivity)).pow 2).const_mul
    (massUnit k^2)
  have hc := tendsto_nhds_unique (h1.congr' (Eventually.of_forall (anchor_ratio hp hk))) h2
  have h0 : 0 ≤ massUnit k := by unfold massUnit QI.mAbs E; positivity
  apply (sq_eq_sq₀ (curve_pos _ _).le h0).mp
  exact mul_left_cancel₀ (pow_ne_zero 2 c_bounds.2.2.ne') (hc.trans (mul_comm _ _))

end SmallCaps.Grid

