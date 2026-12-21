import SmallCaps.BoundaryPrice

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

def gain (o : Bool) (x : ℝ) := if o then √x else x

def arrival (o : Bool) (β : Fin n → ℕ) (a : ℝ) (w : Vec n) (x : ℝ) :=
  (if o then 0 else H β^2)-4*gain o x*a*linearTerm β w

theorem gain_pos (o : Bool) (hx : 0 < x) : 0 < gain o x := by
  unfold gain; split <;> positivity

theorem gain_top (o : Bool) (ht : Tendsto xₙ F atTop) :
    Tendsto (fun i => gain o (xₙ i)) F atTop := by
  cases o
  · exact ht
  exact tendsto_sqrt_atTop.comp ht

theorem Form.force (hf : Form A β a w) (hu : 0 < H β) :
    ∃ d : Vec n, Pattern β d ∧ a*|linearTerm β w| ≤ a*|linearTerm β d| ∧
    a*|linearTerm β w| *moment d ≤ a*|linearTerm β d| *moment w := by
  by_cases hh : normSq w=1 ∧ 1 ≤ |linearTerm β w|
  · exact ⟨w,⟨hu,hh.1,hh.2⟩,le_rfl,le_rfl⟩
  obtain ⟨d,hp,hd⟩ := some_force hu
  refine ⟨d,hp,?_⟩
  rcases hf.length with he|he
  · simp [he]
  have hl := (not_le.mp (fun h => hh ⟨he,h⟩)).le
  have hm : |linearTerm β w| *moment d ≤ |linearTerm β d| *moment w := by
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (moment_hi hp.unit.le))
    linarith only [hl,mul_le_mul_of_nonneg_left (moment_lo he) (abs_nonneg (linearTerm β d)),hd]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hl,hd]) hf.nn,
    by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hm hf.nn⟩

theorem Form.charge_le (hf : Form A β a w) (hu : 0 < H β) (hx : 0 < x) (o : Bool) :
    boundary o (arrival o β a w x) ≤ total o β a w x := by
  obtain ⟨d,hp,h1,h2⟩ := hf.force hu
  have hq := hp.nonzero
  have ha := hf.nn
  apply (hp.upper _ _).trans
  cases o
  · simp only [tariff,arrival,gain,total,Bool.false_eq_true,if_false,sub_sub_cancel]
    rw [add_le_add_iff_left,div_le_iff₀ (abs_pos.mpr hq),
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*x*a)]
    linarith only [mul_le_mul_of_nonneg_left h2 hx.le]
  simp only [tariff,arrival,gain,total,if_true,zero_sub,neg_sq]
  rw [add_le_add_iff_left,div_le_iff₀ (by positivity),mul_pow,mul_pow,mul_pow,sq_sqrt hx.le]
  have ht := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hx.le]

theorem boundary_cont (o : Bool) (ht : Tendsto tₙ F (𝓝 t)) :
    Tendsto (fun i => boundary o (tₙ i)) F (𝓝 (boundary o t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := ((ht.pow 2).sub_const (t^2)).abs.add (ht.sub_const t).abs
  rw [sub_self,sub_self,abs_zero,zero_add] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards with i
  rw [Real.dist_eq]
  exact boundary_modulus _ _ _

structure Close (o : Bool) (xₙ : ι → ℝ) (kₙ : ι → ℕ) (h : ℝ) (F : Filter ι) : Prop
    extends AtWalk o xₙ kₙ F where
  drift : Tendsto (fun i => gain o (xₙ i)*(xₙ i-kₙ i)) F (𝓝 h)

theorem close_walk (ht : Tendsto xₙ F atTop) (hk : ∀ᶠ i in F, QI.parity o (kₙ i))
    (hd : Tendsto (fun i => gain o (xₙ i)*(xₙ i-kₙ i)) F (𝓝 h)) :
    Close o xₙ kₙ h F := by
  refine ⟨⟨ht,hk,?_⟩,hd⟩
  apply (hd.div_atTop (gain_top o ht)).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [mul_div_cancel_left₀ _ (gain_pos o hi).ne']

theorem Close.restrict {G : Filter ι} (hw : Close o xₙ kₙ h F) (hg : G ≤ F) :
    Close o xₙ kₙ h G :=
  ⟨hw.toAtWalk.mono hg,hw.drift.mono_left hg⟩

end SmallCaps.Grid

