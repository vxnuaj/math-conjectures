import SmallCaps.DensityMap

noncomputable section
namespace SmallCaps.Density
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Large Chow
variable {i j₀ : Fin n} {p q c L ρ σ : ℝ} {g : Cube n → ℝ}

def mix (q σ : ℝ) (f : Cube n → ℝ) (x : Cube n) := q+(1-q)*(σ*f x)

theorem mix_bound (hq : 0 ≤ q) (hu : q ≤ 1) (hσ : |σ|=1) (hf : bounded f) :
    bounded (mix q σ f) := by
  intro x
  unfold mix
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,hσ,one_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg hq]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hu) (hf x)]

theorem mix_E (q σ : ℝ) (f : Cube n → ℝ) : E (mix q σ f)=q+(1-q)*(σ*E f) := by
  unfold mix
  simp only [E_add,E_const,E_mul]

theorem mix_weight (q : ℝ) (hσ : |σ|=1) (f : Cube n → ℝ) :
    W (mix q σ f)=(1-q)^2*W f := by
  have h (i : Fin n) : coeff (mix q σ f) i=(1-q)*(σ*coeff f i) := by
    simp only [mix,coeff,add_mul,mul_assoc,E_add,E_mul,X_mean,mul_zero,zero_add]
  have he : σ^2=1 := by rw [← sq_abs,hσ,one_pow]
  simp only [W,normSq,h,mul_pow,he,one_mul,← mul_sum]

theorem move_algebra (ha : b ≤ θ) (hu : θ ≤ 1) : ∃ q : ℝ,
    0 ≤ q ∧ q ≤ 1 ∧ θ=q+(1-q)*b := by
  rcases (ha.trans hu).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hp : 0 < 1-b := sub_pos.mpr h
  refine ⟨(θ-b)/(1-b),div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_iff₀ hp).mpr (by linarith),?_⟩
  field_simp
  ring

theorem move_gain (hh : a ≤ b) (hq : 0 ≤ q) (he : θ=q+(1-q)*b)
    (hv : 0 ≤ a-b^2) (hw : v+b^2=a+x^2) :
    a+(θ-b)^2+(1-q)^2*x^2 ≤ θ^2+(1-q)^2*v := by
  rw [he]
  linarith only [mul_nonneg hq (sub_nonneg.mpr hh),
    mul_nonneg (sq_nonneg q) hv,congrArg (fun w => (1-q)^2*w) hw]

theorem transfer (hf : bounded f) (hw : W f ≤ |coeff f i|)
    (ha : |coeff f i| ≤ θ) (hu : θ ≤ 1) :
    ∃ y ∈ surface θ, W f+(θ-|coeff f i|)^2 ≤ y := by
  obtain ⟨q,hq,hq',he⟩ := move_algebra ha hu
  let σ := sg (coeff f i)
  have hσ : |σ|=1 := by unfold σ sg;split <;> norm_num
  let g := mix q σ (exchange i f)
  have hg : bounded g := mix_bound hq hq' hσ (exchange_bound i hf)
  have hc : E g=θ := by rw [show g=mix q σ (exchange i f) from rfl,mix_E,exchange_E,
    show σ*coeff f i=|coeff f i| from sg_mul _];exact he.symm
  refine ⟨_,⟨_,_,hg,hc,rfl⟩,?_⟩
  have hn := norm_exchange i f
  rw [← sq_abs (coeff f i)] at hn
  have hv : 0 ≤ W f - |coeff f i|^2 := by
    rw [rem_mass f i,add_sub_cancel_left];unfold normSq;positivity
  exact (le_add_of_nonneg_right (show 0 ≤ (1-q)^2*(E f)^2 by positivity)).trans
    ((move_gain hw hq he hv hn).trans_eq (by rw [show g=mix q σ (exchange i f) from rfl,
      mix_weight q hσ]))

end SmallCaps.Density

