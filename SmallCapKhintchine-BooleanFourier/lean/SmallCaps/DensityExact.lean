import SmallCaps.DensityRound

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

def indicatorLevel (p : ℝ) := {v | ∃ (n : ℕ) (s : Finset (Cube n)),
    E (event s)=p ∧ W (event s)=v}

theorem indicator_lower (p : ℝ) : indicatorLevel p ⊆ level p := by
  rintro _ ⟨n,s,he,rfl⟩
  exact ⟨_,_,fun x => by unfold event;split <;> norm_num,he,rfl⟩

theorem dyadic_level (hk : k ≤ 2^m) (hp : p=k/(2:ℝ)^m) (z : ℝ) :
    (IsLUB (level p) z ↔ IsLUB (indicatorLevel p) z) ∧
    (IsGreatest (level p) z ↔ IsGreatest (indicatorLevel p) z) := by
  have hs : ∀ x ∈ level p, ∃ y ∈ indicatorLevel p, x ≤ y := by
    rintro _ ⟨n,f,hf,he,rfl⟩
    obtain ⟨T,hT,h⟩ := pad_round hf hk (he.trans hp)
    exact ⟨_,⟨_,T,hT.trans he,rfl⟩,h⟩
  have hu : upperBounds (level p)=upperBounds (indicatorLevel p) := by
    refine Set.Subset.antisymm (fun _ h _ hx => h (indicator_lower p hx)) ?_
    intro y h x hx
    obtain ⟨w,hw,hl⟩ := hs _ hx
    exact hl.trans (h hw)
  constructor
  · unfold IsLUB;rw [hu]
  constructor
  · rintro ⟨hm,hz⟩
    obtain ⟨y,hy,hh⟩ := hs _ hm
    exact ⟨(hz (indicator_lower p hy) |>.antisymm hh) ▸ hy,hu ▸ hz⟩
  rintro ⟨hm,hz⟩
  exact ⟨indicator_lower p hm,hu.symm ▸ hz⟩

theorem seven_iff {S : Set ℝ} (h₁ : GoodSet (7/8) ⊆ S) (h₂ : S ⊆ RelaxSet (7/8)) :
    (IsLUB S (53/64) ↔ IsLUB (indicatorLevel (1/16)) (1/64)) ∧
    (IsGreatest S (53/64) ↔ IsGreatest (indicatorLevel (1/16)) (1/64)) := by
  have h := first_vote (by norm_num) (by norm_num) h₁ h₂ (1/64)
  have h' := dyadic_level (by decide : 1 ≤ 2^4) (by norm_num : (1:ℝ)/16=(1:ℕ)/(2:ℝ)^4) (1/64)
  rw [show ((7:ℝ)/8)^2+4*(1/64)=53/64 by norm_num,
    show (1-(7:ℝ)/8)/2=1/16 by norm_num] at h
  exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem from_level (hl : 3/4 ≤ θ) (hu : θ ≤ 1)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (he : E f=(1-θ)/2)
    (hz : W f ∈ upperBounds (level ((1-θ)/2))) :
    (∀ x, f x=0 ∨ f x=1) ∧
    IsGreatest (RelaxSet θ) (W (output (toSign f))) := by
  have ht : 0 < θ := by linarith only [hl]
  have hx : E (toSign f)=θ := by rw [sign_E,he];ring
  have hh := (first_relax hl hu _).2.mpr
    ((surface_main θ _).2.mpr ⟨⟨n,f,hf,he,rfl⟩,hz⟩)
  have hw : W (output (toSign f))=θ^2+4*W f := by rw [output_W,sign_W,hx]
  rw [← hw] at hh
  have hb := output_pure (pure ht (output_bound (sign_bound hf))
    (output_cap (sign_bound hf) (by linarith only [hl]) hx) hh.2)
  refine ⟨fun x => ?_,hh⟩
  have hu := hb x
  rw [toSign] at hu
  exact ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hu).imp (fun h => by linarith) (fun h => by linarith)

theorem to_level (hl : 3/4 ≤ θ) (hu : θ ≤ 1) (hf : bounded f)
    (hi : |coeff f i|=θ) (hz : W f ∈ upperBounds (RelaxSet θ)) (hc : cap (coeff f) θ) :
    ∃ g : Cube n → ℝ, (∀ x, g x=0 ∨ g x=1) ∧ E g=(1-θ)/2 ∧
    W f=θ^2+4*W g ∧ IsGreatest (level ((1-θ)/2)) (W g) := by
  obtain ⟨_,_,he,_⟩ := optimal_good (by linarith only [hl] : 0 < θ) hf hc hz
  let σ := sg (coeff f i)
  have hσ : |σ|=1 := by unfold σ sg;split <;>norm_num
  let z := fun x => σ*exchange i f x
  have hb : bounded z := by
    intro x
    rw [show z x=σ*exchange i f x from rfl,abs_mul,hσ,one_mul]
    exact exchange_bound i hf x
  have hv : E z=θ := by
    rw [show z=(fun x => σ*exchange i f x) from rfl,E_mul,exchange_E]
    exact (sg_mul _).trans hi
  have hw : θ^2+W z=W f := by
    have hh := norm_exchange i f
    have ha : σ^2=1 := by rw [← sq_abs,hσ,one_pow]
    rw [he,← sq_abs (coeff f i),hi] at hh
    have h' : W z=W (exchange i f) := by
      simp only [W,normSq,z,scale_coeff,mul_pow,ha,one_mul]
    rw [h']
    linarith only [hh]
  let g := toMass z
  have heg : E g=(1-θ)/2 := by
    have h := sign_E g
    rw [show toSign g=z from sign_mass _,hv] at h
    linarith only [h]
  have hwg : W f=θ^2+4*W g := by rw [← sign_W,show toSign g=z from sign_mass _,hw]
  have hh : IsGreatest (RelaxSet θ) (θ^2+4*W g) := by
    rw [← hwg];exact ⟨⟨_,f,hf,hc,rfl⟩,hz⟩
  have ht := (surface_main θ _).2.mp ((first_relax hl hu _).2.mp hh)
  exact ⟨g,(from_level hl hu (mass_bound hb) heg ht.2).1,heg,hwg,ht⟩

end SmallCaps.Density

