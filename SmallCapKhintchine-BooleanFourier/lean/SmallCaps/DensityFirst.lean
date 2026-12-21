import SmallCaps.DensityMove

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

theorem first_upper (hl : 3/4 ≤ θ) (hu : θ ≤ 1) :
    upperBounds (RelaxSet θ)=upperBounds (surface θ) := by
  refine Set.Subset.antisymm (fun _ h _ hx =>
    h (surface_lower (by linarith : 1/2 ≤ θ) hx)) ?_
  rintro z hz _ ⟨n,f,hf,hc,rfl⟩
  rcases le_or_gt (W f) (3/4) with hw|hw
  · linarith only [hw,hz (spike hl hu),sq_nonneg (θ-3/4)]
  obtain ⟨i,_,hi⟩ := high_projection hf hw
  obtain ⟨y,hy,hh⟩ := transfer hf hi (hc i) hu
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hh.trans (hz hy))

theorem force_cap (hu : θ ≤ 1) (hf : bounded f) (hc : cap (coeff f) θ)
    (hw : 3/4 < W f) (hz : W f ∈ upperBounds (RelaxSet θ)) :
    ∃ i, |coeff f i|=θ ∧ W f ∈ surface θ := by
  obtain ⟨i,hb,hi⟩ := high_projection hf hw
  obtain ⟨y,hy,hh⟩ := transfer hf hi (hc i) hu
  have hl : 1/2 ≤ θ := by linarith only [hb,hc i]
  have hy' := hz (surface_lower hl hy)
  have he : |coeff f i|=θ :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp ((sq_nonneg (θ-|coeff f i|)).antisymm
      (by linarith only [hh,hy'])).symm)).symm
  rw [he,sub_self,zero_pow (by decide : 2≠0),add_zero] at hh
  exact ⟨i,he,(hy'.antisymm hh) ▸ hy⟩

theorem force_interior (hl : 3/4 < θ) (hu : θ ≤ 1)
    (hf : bounded f) (hc : cap (coeff f) θ)
    (hz : W f ∈ upperBounds (RelaxSet θ)) : ∃ i, |coeff f i|=θ := by
  have hw : 3/4 < W f :=
    (lt_add_of_pos_right _ (mul_pos (by norm_num : (0:ℝ)<4)
      (sq_pos_of_pos (sub_pos.mpr hl)))).trans_le (hz (surface_lower
        (by linarith : 1/2 ≤ θ) (spike hl.le hu)))
  obtain ⟨i,hi,_⟩ := force_cap hu hf hc hw hz
  exact ⟨i,hi⟩

theorem first_relax (hl : 3/4 ≤ θ) (hu : θ ≤ 1) (z : ℝ) :
    (IsLUB (RelaxSet θ) z ↔ IsLUB (surface θ) z) ∧
    (IsGreatest (RelaxSet θ) z ↔ IsGreatest (surface θ) z) := by
  have he := first_upper hl hu
  have hs := surface_lower (by linarith : 1/2 ≤ θ)
  constructor
  · unfold IsLUB;rw [he]
  constructor
  · rintro ⟨⟨n,f,hf,hc,rfl⟩,hz⟩
    refine ⟨?_,he ▸ hz⟩
    rcases le_or_gt (W f) (3/4) with hw|hw
    · have hh := hz (hs (spike hl hu))
      have ha : 3/4+4*(θ-3/4)^2 = W f := hh.antisymm
        (by linarith only [sq_nonneg (θ-3/4),hw])
      exact ha ▸ spike hl hu
    obtain ⟨i,_,hi⟩ := force_cap hu hf hc hw hz
    exact hi
  rintro ⟨hm,hz⟩
  exact ⟨hs hm,he.symm ▸ hz⟩

theorem surface_upper (θ z : ℝ) :
    θ^2+4*z ∈ upperBounds (surface θ) ↔ z ∈ upperBounds (level ((1-θ)/2)) := by
  rw [level_surface]
  constructor
  · intro h x hx
    have hh : θ^2+4*x ≤ θ^2+4*z := h ⟨x,hx,rfl⟩
    linarith only [hh]
  rintro h _ ⟨x,hx,rfl⟩
  dsimp only
  linarith only [h hx]

theorem surface_main (θ z : ℝ) :
    (IsLUB (surface θ) (θ^2+4*z) ↔ IsLUB (level ((1-θ)/2)) z) ∧
    (IsGreatest (surface θ) (θ^2+4*z) ↔ IsGreatest (level ((1-θ)/2)) z) := by
  constructor <;> constructor
  · rintro ⟨h,h'⟩
    refine ⟨(surface_upper _ _).mp h,fun y hy => ?_⟩
    linarith only [h' ((surface_upper _ _).mpr hy)]
  · rintro ⟨h,h'⟩
    refine ⟨(surface_upper _ _).mpr h,fun y hy => ?_⟩
    have hh : θ^2+4*((y-θ^2)/4) ∈ upperBounds (surface θ) := by ring_nf;exact hy
    linarith only [h' ((surface_upper _ _).mp hh)]
  · rintro ⟨hm,h⟩
    rw [level_surface] at hm
    obtain ⟨x,hx,he⟩ := hm
    dsimp only at he
    exact ⟨(show x=z by linarith only [he]) ▸ hx,(surface_upper _ _).mp h⟩
  rintro ⟨hm,h⟩
  refine ⟨?_,(surface_upper _ _).mpr h⟩
  rw [level_surface]
  exact ⟨_,hm,rfl⟩

theorem first_vote (hl : 3/4 ≤ θ) (hu : θ ≤ 1) {S : Set ℝ}
    (h₁ : GoodSet θ ⊆ S) (h₂ : S ⊆ RelaxSet θ) (z : ℝ) :
    (IsLUB S (θ^2+4*z) ↔ IsLUB (level ((1-θ)/2)) z) ∧
    (IsGreatest S (θ^2+4*z) ↔ IsGreatest (level ((1-θ)/2)) z) := by
  have h := all_attain (by linarith : 0 < θ) h₁ h₂ (θ^2+4*z)
  have h' := first_relax hl hu (θ^2+4*z)
  have h'' := surface_main θ z
  exact ⟨h.1.trans (h'.1.trans h''.1),h.2.trans (h'.2.trans h''.2)⟩

end SmallCaps.Density

