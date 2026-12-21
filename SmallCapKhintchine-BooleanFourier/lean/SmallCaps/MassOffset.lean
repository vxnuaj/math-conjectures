import SmallCaps.MassSamples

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
variable {jₙ lₙ mₙ : ι → ℕ} {δₙ νₙ : ι → ℝ}

structure Anchor (o : Bool) (xₙ yₙ sₙ : ι → ℝ) (kₙ : ι → ℕ) (F : Filter ι) : Prop
    extends Offset o xₙ yₙ sₙ F where
  parity : ∀ᶠ i in F, QI.parity o (kₙ i)
  error : ∀ᶠ i in F, |xₙ i-kₙ i|=yₙ i

def adjustT (x : ℝ) (k : ℕ) (s : ℝ) := (x-k)/s^2

theorem bounded_over (ht : Tendsto tₙ F atTop) (hb : ∀ᶠ i in F, |Bₙ i| ≤ b) :
    Tendsto (fun i => Bₙ i/tₙ i) F (𝓝 0) := by
  simpa only [Pi.inv_apply,inv_mul_eq_div] using vanishes_bounded ht.inv_tendsto_atTop hb

theorem round_floor (ht : Tendsto tₙ F atTop) (hb : 0 < b) :
    Tendsto (fun i => (⌊b*tₙ i⌋₊:ℝ)/tₙ i) F (𝓝 b) := by
  have hh := (ht.const_div_atTop 1).const_sub b
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    linarith only [Nat.lt_floor_add_one (b*tₙ i)]
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ hi]
  exact Nat.floor_le (by positivity)

theorem floor_large (ht : Tendsto tₙ F atTop) (hb : 0 < b) (k : ℕ) :
    ∀ᶠ i in F, k ≤ ⌊b*tₙ i⌋₊ := by
  filter_upwards [(ht.const_mul_atTop hb).eventually (eventually_ge_atTop (k:ℝ))] with i hi
  exact Nat.le_floor hi

theorem Anchor.err (ha : Anchor o xₙ yₙ sₙ kₙ F) :
    ∀ᶠ i in F, |xₙ i-kₙ i| ≤ 2 ∧ xₙ i-kₙ i≠0 := by
  filter_upwards [ha.width,ha.error] with i hi he
  exact ⟨he.le.trans hi.2,abs_pos.mp (he.symm ▸ hi.1)⟩

theorem Anchor.shift_lim (ha : Anchor o xₙ yₙ sₙ kₙ F) :
    Tendsto (fun i => adjustT (xₙ i) (kₙ i) (sₙ i)) F (𝓝 0) :=
  bounded_over ((tendsto_pow_atTop (by decide : 2≠0)).comp ha.grow)
    (ha.err.mono fun _ h => h.1)

theorem Anchor.nonzero (ha : Anchor o xₙ yₙ sₙ kₙ F) :
    ∀ᶠ i in F, adjustT (xₙ i) (kₙ i) (sₙ i)≠0 := by
  filter_upwards [ha.err,ha.grow.eventually (eventually_gt_atTop 0)] with i hi hs
  exact div_ne_zero hi.2 (by positivity)

theorem Anchor.main (ha : Anchor o xₙ yₙ sₙ kₙ F) :
    Tendsto (fun i => (kₙ i:ℝ)/xₙ i) F (𝓝 1) := by
  have ht := (bounded_over ha.top (ha.err.mono fun _ h => h.1)).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [ha.top.eventually (eventually_gt_atTop 0)] with i hi
  rw [sub_div,div_self hi.ne',sub_sub_cancel]

theorem Anchor.center (ha : Anchor o xₙ yₙ sₙ kₙ F)
    (ht : Tendsto (fun i => toll (jₙ i) (lₙ i)/sₙ i^4) F (𝓝 b)) :
    Tendsto (fun i => Grid.center (kₙ i) (jₙ i) (lₙ i)/xₙ i) F (𝓝 1) := by
  have hm := ha.main.add (ht.mul (ha.small (by decide : 4<8)))
  rw [mul_zero,add_zero] at hm
  apply hm.congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0)] with i hi
  rw [Grid.center,add_div,div_mul_div_cancel₀ (by positivity)]

theorem Anchor.lag (ha : Anchor o xₙ yₙ sₙ kₙ F)
    (ht : Tendsto (fun i => toll (jₙ i) (lₙ i)/sₙ i^4) F (𝓝 b)) :
    Tendsto (fun i => (toll (jₙ i) (lₙ i)-(xₙ i-kₙ i))/sₙ i^4) F (𝓝 b) := by
  have he := bounded_over ((tendsto_pow_atTop (by decide : 4≠0)).comp ha.grow)
    (ha.err.mono fun _ h => h.1)
  simpa only [sub_div,sub_zero,Function.comp_apply] using ht.sub he

theorem toll_lim (ht : Tendsto sₙ F atTop)
    (hl : Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b)) (j : ℕ) :
    Tendsto (fun i => toll j (lₙ i)/sₙ i^4) F (𝓝 (j*b^4)) := by
  have he := ((hl.pow 4).sub ((hl.pow 2).div_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp ht))).const_mul (j:ℝ)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [toll,charge,Function.comp_apply]
  field_simp

end SmallCaps.Grid

