import SmallCaps.DensityFirst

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

def rise (b θ : ℝ) := 2*(b-3/4)*(θ-b)+4*(θ-b)^2

theorem rise_mono (ha : b ≤ a) (hl : 3/4 ≤ a) (hh : a ≤ θ) : rise a θ ≤ rise b θ := by
  unfold rise
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl),sq_nonneg (a-b)]

theorem rise_gain (hh : a ≤ b^2+3*(1-b)/4) (hl : 3/4 ≤ b) (hp : b ≤ 1)
    (hq : 0 ≤ q) (hu : q ≤ 1) (he : θ=q+(1-q)*b)
    (hw : v+b^2=a+x^2) :
    a+rise b θ ≤ θ^2+(1-q)^2*v := by
  have ht : 4*(θ-b)^2 ≤ q^2*(1-b) := by
    rw [he]
    linarith only [mul_nonneg (sq_nonneg q)
      (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hl))]
  have hs := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*q-q^2 by nlinarith)
  unfold rise
  rw [he] at ht ⊢
  linarith only [ht,hs,mul_nonneg (sq_nonneg (1-q)) (sq_nonneg x),
    congrArg (fun y => (1-q)^2*y) hw]

theorem rise_transfer (hf : bounded f) (hw : 3/4 < W f)
    (hc : cap (coeff f) θ) (hu : θ ≤ 1) (hz : z ∈ upperBounds (RelaxSet θ)) :
    ∃ i, 3/4 < |coeff f i| ∧ W f+rise |coeff f i| θ ≤ z := by
  obtain ⟨i,hb,hi⟩ := high_weight hf hw
  obtain ⟨q,hq,hq',he⟩ := move_algebra (hc i) hu
  let σ := sg (coeff f i)
  have hσ : |σ|=1 := by unfold σ sg;split <;> norm_num
  let g := mix q σ (exchange i f)
  have hg : bounded g := mix_bound hq hq' hσ (exchange_bound i hf)
  have he' : E g=θ := by rw [show g=mix q σ (exchange i f) from rfl,mix_E,exchange_E,
    show σ*coeff f i=|coeff f i| from sg_mul _];exact he.symm
  have h := hz (surface_lower (show 1/2 ≤ θ by linarith only [hb,hc i])
    ⟨_,g,hg,he',rfl⟩)
  rw [show g=mix q σ (exchange i f) from rfl,mix_weight q hσ] at h
  have hn := norm_exchange i f
  rw [← sq_abs (coeff f i)] at hn
  exact ⟨i,hb,(rise_gain hi hb.le (cap_one hf i) hq hq' he hn).trans h⟩

theorem growth (hl : 3/4 ≤ a) (ha : a ≤ θ) (hu : θ ≤ 1)
    (hy : IsLUB (RelaxSet a) y) (hz : IsLUB (RelaxSet θ) z) : y+rise a θ ≤ z := by
  rw [← le_sub_iff_add_le]
  apply hy.2
  rintro _ ⟨n,f,hf,hc,rfl⟩
  rw [le_sub_iff_add_le]
  rcases le_or_gt (W f) (3/4) with hw|hw
  · refine le_trans (add_le_add hw (rise_mono hl hl ha)) ?_
    have h := hz.1 (surface_lower (show 1/2 ≤ θ by linarith) (spike (hl.trans ha) hu))
    simpa only [rise,sub_self,mul_zero,zero_mul,zero_add] using h
  obtain ⟨i,_,hi⟩ := rise_transfer hf hw (fun j => (hc j).trans ha) hu hz.1
  exact le_trans (add_le_add le_rfl (rise_mono (hc i) hl ha)) hi

theorem dyadic_coeff (hf : boolean f) (i : Fin n) :
    ∃ k : ℕ, |coeff f i|=k/2^(n-1) := by
  let G := fun x : Cube n => if f x*X x i=1 then (1:ℤ) else 0
  have h (x) : f x*X x i=2*(G x:ℝ)-1 := by
    have hx : |f x*X x i|=1 := by rw [abs_mul,hf];unfold X;split <;>norm_num
    unfold G
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with h|h <;> norm_num [h]
  let l : ℤ := (∑ x, G x)-2^(n-1)
  have he : coeff f i=(l:ℝ)/2^(n-1) := by
    rw [coeff,E]
    simp only [h,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    have hcard : Fintype.card (Cube n)=2^n := by simp [Cube]
    rw [hcard]
    unfold l
    push_cast
    rw [show (2:ℝ)^n=2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (Fin.pos i)]]
    field_simp
  exact ⟨l.natAbs,by rw [he,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(n-1))];simp⟩


def gridCap (n : ℕ) (θ : ℝ) : ℝ :=
    max (3/4) (⌊θ*2^(n-1)⌋₊/(2:ℝ)^(n-1))

theorem grid_gap (hl : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hf : boolean f) (hc : cap (coeff f) θ) (hz : IsLUB (RelaxSet θ) z) :
    W f + rise (gridCap n θ) θ ≤ z := by
  have hp : (0:ℝ) < 2^(n-1) := by positivity
  have ha : gridCap n θ ≤ θ := max_le hl
    ((div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (by linarith only [hl]) hp.le)))
  have ht : 3/4 ≤ gridCap n θ := le_max_left _ _
  have hd : cap (coeff f) (gridCap n θ) := by
    intro i
    obtain ⟨k,hk⟩ := dyadic_coeff hf i
    have h := hc i
    rw [hk,div_le_iff₀ hp] at h
    rw [hk]
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_floor h)) hp.le)
      (le_max_right _ _)
  obtain ⟨y,hy⟩ := all_lub (show 0 < gridCap n θ by linarith only [ht])
  obtain ⟨h₁,h₂,_⟩ := good_inclusions (gridCap n θ)
  have h := hy _ (h₁.trans h₂) (Set.Subset.refl _)
  have hw : W f ≤ y := h.1 ⟨_,f,fun x => (hf x).le,hd,rfl⟩
  exact le_trans (add_le_add hw le_rfl) (growth ht ha hu h hz)

theorem dyadic_necessary (hl : 3/4 < θ) (hu : θ ≤ 1)
    (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) : ∃ k : ℕ, θ=k/2^(n-1) := by
  obtain ⟨i,hi⟩ := force_interior hl hu hf hc hz
  rw [← hi]
  exact dyadic_coeff (pure (by linarith : 0 < θ) hf hc hz) i

theorem no_finite (hl : 3/4 < θ) (hu : θ ≤ 1)
    (hd : ∀ n k : ℕ, θ≠k/(2:ℝ)^n) {S : Set ℝ}
    (h₁ : GoodSet θ ⊆ S) (h₂ : S ⊆ RelaxSet θ) (z : ℝ) : ¬ IsGreatest S z := by
  intro h
  obtain ⟨⟨n,f,hf,hc,rfl⟩,hz⟩ := (all_attain (by linarith) h₁ h₂ z).2.mp h
  obtain ⟨k,hk⟩ := dyadic_necessary hl hu hf hc hz
  exact hd _ _ hk

end SmallCaps.Density

