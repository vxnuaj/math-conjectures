import SmallCaps.GridExamples

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {P P' : (i : ι) → Fin (N i) → ℤ} {bq' : (i : ι) → Fin (N i) → ℕ}

def large (i : ℕ) := 2*i+2
def plenty (o : Bool) (i : ℕ) := QI.widths o ((large i)^6)
def sparse (o : Bool) (i : ℕ) := spike (plenty o i) (large i)

theorem large_two (i : ℕ) : 2 ≤ large i := by unfold large; omega
theorem large_even (i : ℕ) : Even (large i) := ⟨i+1,by unfold large; omega⟩
theorem large_top : Tendsto large atTop atTop :=
  tendsto_atTop_mono (fun i => show i ≤ large i by unfold large; omega) tendsto_id

theorem sparse_par (o : Bool) (i : ℕ) : phaseParity o (lift (sparse o i)) :=
  spike_par (QI.widths_parity _ _) (large_even i)

theorem sparse_size (o : Bool) (i : ℕ) : large i^6 ≤ size (sparse o i) := by
  rw [sparse,spike_size,plenty,QI.widths]
  omega

theorem sparse_pos (o : Bool) (i : ℕ) : 0 < size (sparse o i) :=
  (pow_pos ((by decide : 0<2).trans_le (large_two i)) 6).trans_le (sparse_size _ _)

theorem sparse_grow (o : Bool) : Tendsto (fun i => size (sparse o i)) atTop atTop :=
  tendsto_atTop_mono (fun i => (le_self_pow₀ ((by decide : 1 ≤ 2).trans
    (large_two i)) (by decide : 6≠0)).trans (sparse_size _ _)) large_top

theorem sparse_excess (o : Bool) (i : ℕ) :
    (large i:ℝ) ≤ H (sparse o i) := by
  have hp : 2 ≤ (large i:ℝ) := by exact_mod_cast large_two i
  rw [sparse,spike_H]
  have hh := charge_ge (show large i ≠ 1 by have := large_two i; omega)
  nlinarith only [hh,hp]

theorem sparse_high (o : Bool) (i : ℕ) : 0 < H (sparse o i) :=
  lt_of_lt_of_le (by exact_mod_cast (show 0 < large i from (by decide : 0<2).trans_le
    (large_two i))) (sparse_excess _ _)

theorem sparse_lim (o : Bool) : Tendsto (fun i => theta (sparse o i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => (large i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp large_top
  apply squeeze_zero (fun _ => theta_nn _) _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hh)
  intro i
  have hp : 2 ≤ (large i:ℝ) := by exact_mod_cast large_two i
  have h1 : 1 ≤ (large i:ℝ) := by linarith only [hp]
  have he : (large i:ℝ)^6 ≤ (size (sparse o i):ℝ) := by exact_mod_cast sparse_size o i
  have h2 := sparse_pos o i
  have hx : H (sparse o i) ≤ (large i:ℝ)^4 := by
    rw [sparse,spike_H,charge]; exact sub_le_self _ (sq_nonneg _)
  rw [theta,div_le_div_iff₀ (by positivity) (by linarith only [hp]),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [← pow_succ]
  exact (pow_le_pow_right₀ h1 (by decide : 4+1 ≤ 6)).trans he

theorem sparse_rebate (o : Bool) :
    Tendsto (fun i => rebate o (sparse o i)/scale o (sparse o i) 0) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => H (sparse o i)) atTop atTop :=
    tendsto_atTop_mono (sparse_excess _) (tendsto_natCast_atTop_atTop.comp large_top)
  cases o
  · simp [rebate]
  apply hh.inv_tendsto_atTop.congr'
  filter_upwards with i
  have hs := sparse_pos true i
  have he := sparse_high true i
  simp only [Pi.inv_apply,scale,QI.power,if_true,zero_pow (by decide : 2≠0),add_zero,rebate,if_neg he.ne',theta]
  field_simp

theorem sparse_chart (o : Bool) :
    Chart o (fun i => unitRow (sparse o i) 0 0) (sparse o) (fun _ => 0) (fun _ => 0) atTop where
  grow := sparse_grow _
  load := (sparse_lim _).eventually_le_const zero_lt_one
  unit := Eventually.of_forall fun _ => by simp [normSq]
  ortho := Eventually.of_forall fun _ => by simp [QI.orth]
  parity := Eventually.of_forall (sparse_par _)
  light := sparse_lim o
  small := tendsto_const_nhds
  nn := Eventually.of_forall fun _ => le_rfl
  length := Eventually.of_forall fun _ => Or.inl rfl
  eq := by
    filter_upwards with i
    ext j
    exact (abs_of_nonneg (by simp [unitRow,addRow,radius,coeffs]; positivity)).symm

theorem lower_attained (o : Bool) : Attained o (lower o) := by
  apply attained (sparse_chart o) _ (sparse_rebate o)
  · filter_upwards with i
    cases o <;> simp [lead,lower,scale,QI.power]
  filter_upwards with i
  have hh := sparse_high o i
  have hs := sparse_pos o i
  cases o <;> simp only [scale,QI.power,if_true,Bool.false_eq_true,if_false,theta] <;>
    positivity

/-- Both endpoints of the local loss-to-cost ratio are sharp at
each parity, including optimization over the spacing and the grid. -/
theorem sharp_inverse :
    ∀ o : Bool, Attained o (lower o) ∧ Attained o (upper o) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (A : Vec n),
      normSq A=1 → fourth A ≤ δ → endpointGap o A ≤ δ → Tight o A ε :=
  fun o => ⟨lower_attained o,upper_attained o,fun _ he => near_inverse o he⟩

end SmallCaps.Grid

