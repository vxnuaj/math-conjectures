import SmallCaps.MassMix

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

/-- One root survives in the limit of a linear equation. -/
theorem root_branch (ht : Tendsto tₙ F (𝓝 0)) (hb : Tendsto Bₙ F (𝓝 b))
    (hr : Tendsto rₙ F (𝓝 r)) (hp : 0 < b) :
    ∃ uₙ : ι → ℝ, Tendsto uₙ F (𝓝 (-r/(2*b))) ∧
      ∀ᶠ i in F, tₙ i*uₙ i^2+2*Bₙ i*uₙ i+rₙ i=0 := by
  have hd := (hb.pow 2).sub (ht.mul hr)
  rw [zero_mul,sub_zero] at hd
  have hh := hb.add hd.sqrt
  rw [sqrt_sq hp.le,← two_mul] at hh
  refine ⟨_,hr.neg.div hh (by positivity),?_⟩
  filter_upwards [hd.eventually_const_le (sq_pos_of_pos hp),
    hh.eventually_const_lt (show (0:ℝ)<2*b by positivity)] with i he hi
  dsimp only [Pi.neg_apply,Pi.div_apply] at *
  field_simp
  linarith only [congrArg (fun y => rₙ i*y) (sq_sqrt he)]

theorem vanishes_bounded (ht : Tendsto tₙ F (𝓝 0))
    (hb : ∀ᶠ i in F, |rₙ i| ≤ b) :
    Tendsto (fun i => tₙ i*rₙ i) F (𝓝 0) := by
  have hh := ht.abs.mul_const b
  rw [abs_zero,zero_mul] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards [hb] with i hi
  rw [Real.dist_eq,sub_zero,abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

def toll (j l : ℕ) := (j:ℝ)*charge l
def center (k j l : ℕ) := (k:ℝ)+toll j l
def shiftR (x : ℝ) (k j l : ℕ) :=
  (x-k) - (toll j l-(x-k))^2/x

/-- Normalized values U,V of the changes in the heavy block's variance
and in one of its coefficients. -/
structure Param (x : ℝ) (k j l : ℕ) (t z u v : ℝ) : Prop where
  xpos : 0 < x
  count : 0 < j
  base : 2 ≤ l
  nz : t ≠ 0
  pos : 1 ≤ z
  fst : (t*((1/(j:ℝ)-1/x)/z^2))*u^2 +
    2*(((l:ℝ)^2-center k j l/x)/z^2)*u + shiftR x k j l/(z^2*t)=0
  snd : (t*(1/((j:ℝ)*z^2)))*v^2+2*((l:ℝ)/z)*v+ -u=0

theorem design (htop : Tendsto xₙ F atTop)
    (hj : ∀ᶠ i in F, 0 < jₙ i) (hl : ∀ᶠ i in F, 2 ≤ lₙ i)
    (hz : ∀ᶠ i in F, 1 ≤ νₙ i) (hd : ∀ᶠ i in F, tₙ i ≠ 0)
    (ht : Tendsto tₙ F (𝓝 0))
    (hb : Tendsto (fun i => (lₙ i:ℝ)/νₙ i) F (𝓝 b)) (hb' : 0 < b)
    (hs : Tendsto (fun i => ((lₙ i:ℝ)^2-center (kₙ i) (jₙ i) (lₙ i)/xₙ i)/νₙ i^2)
      F (𝓝 s)) (hs' : 0 < s)
    (hr : Tendsto (fun i => shiftR (xₙ i) (kₙ i) (jₙ i) (lₙ i)/(νₙ i^2*tₙ i)) F (𝓝 r)) :
    ∃ uₙ vₙ : ι → ℝ, Tendsto uₙ F (𝓝 (-r/(2*s))) ∧
      Tendsto vₙ F (𝓝 (-r/(4*s*b))) ∧
      ∀ᶠ i in F, Param (xₙ i) (kₙ i) (jₙ i) (lₙ i) (tₙ i) (νₙ i) (uₙ i) (vₙ i) := by
  have h1 : ∀ᶠ i in F, |(1/(jₙ i:ℝ)-1/xₙ i)/νₙ i^2| ≤ 1 := by
    filter_upwards [hj,hz,htop.eventually (eventually_ge_atTop 1)] with i hi hv hx
    have hu : (1:ℝ) ≤ jₙ i := by exact_mod_cast hi
    have he := zero_lt_one.trans_le hx
    rw [abs_div,abs_of_nonneg (sq_nonneg (νₙ i)),div_le_iff₀ (by have := zero_lt_one.trans_le hv; positivity),
      one_mul]
    apply le_trans _ (one_le_pow₀ hv)
    have h := one_div_le_one_div_of_le zero_lt_one hu
    have h' := one_div_le_one_div_of_le zero_lt_one hx
    rw [one_div_one] at h h'
    exact abs_le.mpr ⟨by linarith only [h',show 0 ≤ 1/(jₙ i:ℝ) by positivity],
      by linarith only [h,show 0 ≤ 1/xₙ i by positivity]⟩
  have h2 : ∀ᶠ i in F, |1/((jₙ i:ℝ)*νₙ i^2)| ≤ 1 := by
    filter_upwards [hj,hz] with i hi hv
    have hu : (1:ℝ) ≤ jₙ i := by exact_mod_cast hi
    rw [abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hu
      (one_le_pow₀ hv))).trans (by norm_num)
  obtain ⟨U,hU,hu⟩ := root_branch (vanishes_bounded ht h1) hs hr hs'
  obtain ⟨V,hV,hv⟩ := root_branch (vanishes_bounded ht h2) hb hU.neg hb'
  rw [show - -(-r/(2*s))/(2*b) = -r/(4*s*b) by ring] at hV
  refine ⟨U,V,hU,hV,?_⟩
  filter_upwards [htop.eventually (eventually_gt_atTop 0),hj,hl,hd,hz,hu,hv]
    with i hx hi ha hn he hf hh
  exact ⟨hx,hi,ha,hn,he,hf,hh⟩

end SmallCaps.Grid

