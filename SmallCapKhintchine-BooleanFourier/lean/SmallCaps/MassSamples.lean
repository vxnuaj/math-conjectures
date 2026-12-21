import SmallCaps.MassProjection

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

structure Samples (o : Bool) (xₙ : ι → ℝ) (kₙ jₙ lₙ : ι → ℕ) (rₙ δₙ : ι → ℝ)
    (F : Filter ι) : Prop where
  top : Tendsto xₙ F atTop
  parity : ∀ᶠ i in F, QI.parity o (kₙ i)
  fits : ∀ᶠ i in F, Recipe (xₙ i) (kₙ i) (jₙ i) (lₙ i) (rₙ i) (δₙ i)
  ratio : Tendsto (fun i => center (kₙ i) (jₙ i) (lₙ i)/xₙ i) F (𝓝 1)
  variance : Tendsto rₙ F (𝓝 0)
  residual : Tendsto (fun i => (jₙ i:ℝ)*δₙ i^2) F (𝓝 0)

theorem build_samples (htop : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, QI.parity o (kₙ i))
    (ht : Tendsto tₙ F (𝓝 0)) (hu : Tendsto uₙ F (𝓝 u)) (hv : Tendsto vₙ F (𝓝 v))
    (hm : Tendsto (fun i => center (kₙ i) (jₙ i) (lₙ i)/xₙ i) F (𝓝 1))
    (hp : ∀ᶠ i in F, Param (xₙ i) (kₙ i) (jₙ i) (lₙ i) (tₙ i) (νₙ i) (uₙ i) (vₙ i)) :
    Samples o xₙ kₙ jₙ lₙ (fun i => tₙ i*uₙ i)
      (fun i => tₙ i*vₙ i/((jₙ i:ℝ)*νₙ i)) F := by
  have hl := ht.mul hv
  have ha := ht.mul hu
  rw [zero_mul] at hl ha
  refine ⟨htop,hk,?_,hm,ha,?_⟩
  · filter_upwards [hp,hl.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with i hi hh
    apply hi.recipe
    have hj : (1:ℝ) ≤ jₙ i := by exact_mod_cast hi.count
    have hg := one_le_mul_of_one_le_of_one_le hj hi.pos
    have hz := zero_lt_one.trans_le hg
    rw [abs_div,abs_of_pos hz,div_le_iff₀ hz,one_mul]
    exact hh.trans hg
  have hh := hl.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hh
  filter_upwards [hp] with i hi
  have hj : (1:ℝ) ≤ jₙ i := by exact_mod_cast hi.count
  have ht := zero_lt_one.trans_le hj
  have hz := zero_lt_one.trans_le hi.pos
  rw [div_pow,mul_pow (jₙ i:ℝ)]
  field_simp
  linarith only [le_mul_of_one_le_right (sq_nonneg (tₙ i*vₙ i))
    (one_le_mul_of_one_le_of_one_le hj (one_le_pow₀ hi.pos (n:=2)))]

variable (hs : Samples o xₙ kₙ jₙ lₙ rₙ δₙ F)
include hs

theorem Samples.approach :
    Approach o (fun i => trial (kₙ i) (jₙ i) (lₙ i) (δₙ i))
      (fun i => space (kₙ i) (jₙ i) (lₙ i) (δₙ i))
      (fun i => lift (walkVec (kₙ i) (jₙ i) (lₙ i))) F := by
  have hn := hs.fits.mono fun _ h => h.row
  refine ⟨hn.mono fun _ h => h.1,hs.top.inv_tendsto_atTop.congr'
    (hn.mono fun _ h => h.four.symm),hs.fits.mono fun _ h => h.positive,?_,?_⟩
  · filter_upwards [hs.parity,hs.fits] with i hi hf
    exact walk_parity _ hf.base hi
  have ht := ((hs.ratio.add (hs.variance.div_atTop hs.top)).sub_const 1).abs
  rw [add_zero,sub_self,abs_zero] at ht
  have hm : Tendsto (fun i => if o then (jₙ i:ℝ)*δₙ i^2 else √((jₙ i:ℝ)*δₙ i^2))
      F (𝓝 0) := by
    cases o
    · simpa only [Bool.false_eq_true,if_false,sqrt_zero] using hs.residual.sqrt
    exact hs.residual
  have hh := ht.add hm
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [hs.fits] with i hi
  rw [phaseCost,hi.error_sq,hi.sq,hi.row.four,one_div,div_inv_eq_mul,inv_mul_eq_div,add_div]

theorem Samples.project :
    Tendsto (fun i => rho (kₙ i) (jₙ i) (lₙ i) (δₙ i)) F (𝓝 1) :=
  hs.approach.project

theorem Samples.prescribed :
    Prescribed o (fun i => trial (kₙ i) (jₙ i) (lₙ i) (δₙ i))
      (fun i => walkVec (kₙ i) (jₙ i) (lₙ i))
      (fun i => motion (kₙ i) (jₙ i) (lₙ i) (δₙ i))
      (fun i => direction (kₙ i) (jₙ i) (lₙ i) (δₙ i)) xₙ F :=
  ⟨hs.approach.chart,hs.fits.mono fun _ h => h.pos,hs.fits.mono fun _ h => h.row.2⟩


def Offers (o : Bool) (x y : ℝ) := ∃ z ∈ costsAt o x, z ≤ y

theorem Samples.offer [F.IsCountablyGenerated] (hw : ∀ᶠ i in F, 0 < Bₙ i)
    (ht : Tendsto tₙ F (𝓝 b)) (hb : 0 < b)
    (hu : ∀ᶠ i in F,
      total o (walkVec (kₙ i) (jₙ i) (lₙ i)) (motion (kₙ i) (jₙ i) (lₙ i) (δₙ i))
        (direction (kₙ i) (jₙ i) (lₙ i) (δₙ i)) (xₙ i)/Bₙ i ≤ tₙ i) (hc : 0 < c) :
    ∀ᶠ i in F, Offers o (xₙ i) ((1+c)*(b*Bₙ i)) := by
  have he := (ht.const_mul (1+c/2)).eventually_le_const
    (show (1+c/2)*b < (1+c)*b by nlinarith only [hc,hb])
  filter_upwards [hs.fits,hs.prescribed.relative (half_pos hc),hu,hw,he]
    with i hi hh h1 h2 h3
  refine ⟨_,⟨_,_,hi.row,rfl⟩,?_⟩
  have h4 := (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+c/2 by positivity)).trans h3
  rw [← mul_div_assoc,div_le_iff₀ h2] at h4
  linarith only [h4,(abs_le.mp hh).2]

end SmallCaps.Grid

