import SmallCaps.MassOffset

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

theorem Anchor.bend (ha : Anchor o xₙ yₙ sₙ kₙ F)
    (ht : Tendsto (fun i => toll (jₙ i) (lₙ i)/sₙ i^4) F (𝓝 h))
    (hl : Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b)) :
    Tendsto (fun i => ((lₙ i:ℝ)^2-Grid.center (kₙ i) (jₙ i) (lₙ i)/xₙ i)/sₙ i^2)
      F (𝓝 (b^2)) := by
  have he := (hl.pow 2).sub ((ha.center ht).div_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp ha.grow))
  simpa only [sub_zero,sub_div,div_pow,Function.comp_apply] using he

theorem Anchor.oddR (ha : Anchor true xₙ yₙ sₙ kₙ F)
    (ht : Tendsto (fun i => toll (jₙ i) (lₙ i)/sₙ i^4) F (𝓝 h)) :
    Tendsto (fun i => shiftR (xₙ i) (kₙ i) (jₙ i) (lₙ i)/
      (sₙ i^2*adjustT (xₙ i) (kₙ i) (sₙ i))) F (𝓝 1) := by
  have hh := (((ha.lag ht).pow 2).mul ha.shift_lim).const_sub 1
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0),ha.err,ha.error,
    ha.equation,ha.top.eventually (eventually_gt_atTop 0)] with i hi hd hm he hx
  change xₙ i*yₙ i^2=sₙ i^10 at he
  rw [← hm,sq_abs] at he
  have hn := hd.2
  rw [adjustT,shiftR,mul_div_cancel₀ _ (by positivity)]
  rw [sub_div (xₙ i-kₙ i),div_self hn]
  congr 1
  field_simp
  linarith only [congrArg (fun r => (toll (jₙ i) (lₙ i)-(xₙ i-kₙ i))^2*r) he,he]

theorem Anchor.backR (ha : Anchor false xₙ yₙ sₙ kₙ F)
    (ht : Tendsto (fun i => toll (jₙ i) (lₙ i)/sₙ i^4) F (𝓝 h))
    (hu : ∀ᶠ i in F, xₙ i-kₙ i= -yₙ i) :
    Tendsto (fun i => shiftR (xₙ i) (kₙ i) (jₙ i) (lₙ i)/
      (sₙ i^2*adjustT (xₙ i) (kₙ i) (sₙ i))) F (𝓝 (1+h^2)) := by
  apply (((ha.lag ht).pow 2).const_add 1).congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0),ha.err,ha.equation,hu]
    with i hi hd he hf
  change xₙ i*yₙ i=sₙ i^8 at he
  rw [adjustT,shiftR,mul_div_cancel₀ _ (by positivity)]
  rw [sub_div (xₙ i-kₙ i),div_self hd.2,← div_mul_eq_div_div,hf,mul_neg,he,div_neg_eq_neg_div,
    sub_neg_eq_add,div_pow,← pow_mul,sub_neg_eq_add]

theorem sparse_samples (ha : Anchor o xₙ yₙ sₙ kₙ F)
    (hj : 0 < j) (hb : 0 < b)
    (hr : ∀ lₙ : ι → ℕ, Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b) →
      Tendsto (fun i => shiftR (xₙ i) (kₙ i) j (lₙ i)/
        (sₙ i^2*adjustT (xₙ i) (kₙ i) (sₙ i))) F (𝓝 r)) :
    ∃ (lₙ : ι → ℕ) (rₙ δₙ : ι → ℝ), Samples o xₙ kₙ (fun _ => j) lₙ rₙ δₙ F ∧
      Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b) ∧
      Tendsto (fun i => |δₙ i| *sₙ i^3/yₙ i) F (𝓝 (|-r/(4*b^2*b)|/j)) := by
  let lₙ i := ⌊b*sₙ i⌋₊
  have hl : Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b) := round_floor ha.grow hb
  have hh := toll_lim ha.grow hl j
  obtain ⟨U,V,hU,hV,hp⟩ := design ha.top (Eventually.of_forall fun _ => hj)
    (floor_large ha.grow hb 2) (ha.grow.eventually (eventually_ge_atTop 1)) ha.nonzero
    ha.shift_lim hl hb (ha.bend hh hl) (by positivity) (hr _ hl)
  refine ⟨lₙ,_,_,build_samples ha.top ha.parity ha.shift_lim hU hV (ha.center hh) hp,hl,?_⟩
  apply (hV.abs.div_const (j:ℝ)).congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0),ha.error,ha.width] with i hi he hw
  have hy := hw.1
  rw [adjustT,abs_div,abs_mul,abs_div,he,abs_of_nonneg (sq_nonneg (sₙ i)),
    abs_of_pos (show 0 < (j:ℝ)*sₙ i by positivity)]
  field_simp

end SmallCaps.Grid

