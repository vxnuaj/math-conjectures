import SmallCaps.ActiveLoss

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Slice

theorem lost_large (s : Finset (Fin n)) (hη : 0 < η) (hr : η ≤ 1/2)
    (hk : η*s.card ≤ energy s d) :
    η^2/24*s.card ≤ tax d := by
  have h := tax_line s d (η/2)
  have hn := energy_nn s d
  linarith only [h,mul_le_mul_of_nonneg_left hk hη.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hη.le) hn,
    mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α:=ℝ) s.card)]

theorem decay_rate (hc : 0 < c) (j : ℕ) :
    Tendsto (fun y : ℝ => y^j*exp (-c*y)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hc)).div_const (c^j)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with y
  simp only [Function.comp_def,id,neg_mul,mul_pow]
  field_simp

theorem small_exponential (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, Odd k → exp (-c*k) ≤ η*u k := by
  have h := (decay_rate hc 1).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_lt_const (half_pos hη)] with k hk ho
  have hp : (1:ℝ) ≤ k := by exact_mod_cast ho.pos
  have h₁ : (1:ℝ)/2 ≤ k*u k := (Switch.M_half ho).le.trans
    (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) (u_pos ho.pos).le)
  simp only [Function.comp_def,pow_one] at hk
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hp)
  linarith only [hk,mul_le_mul_of_nonneg_left h₁ hη.le]


theorem odd_atom_limit (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k →
    ∀ {n : ℕ} (s : Finset (Fin n)), s.card=k → ∀ (w : Vec n) (p : ℤ),
      slab s 1 (2*(p:ℝ)+1) (fun x => exp (lin w x)) ≤ exp (normSq w/2)*((1+ε)*u k) := by
  let η := min (ε/4) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hr : η ≤ 1/2 := min_le_right _ _
  have h₁ : η ≤ ε/4 := min_le_left _ _
  filter_upwards [small_exponential (by positivity : 0 < η/8) hη,
    small_exponential (by positivity : 0 < η^2/24) zero_lt_one]
    with k hsmall hlarge ho n s hs w p
  have hu := u_pos ho.pos
  subst k
  rcases le_total (energy s w) (η*s.card) with h|h
  · apply (atom_bound_at p ho hη hr h).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hbound : 1/(1-η) ≤ 1+2*η := by
      rw [div_le_iff₀ (by linarith : 0 < 1-η)]
      linarith only [mul_le_mul_of_nonneg_left hr hη.le]
    rw [show u s.card/(1-η)=u s.card*(1/(1-η)) by ring]
    linarith only [hsmall ho,mul_le_mul_of_nonneg_left hbound hu.le,
      mul_le_mul_of_nonneg_right h₁ hu.le,mul_pos he hu]
  have hslab : slab s 1 (2*(p:ℝ)+1) (fun x => exp (lin w x)) ≤ E (fun x => exp (lin w x)) := by
    apply E_le
    intro x
    split
    · exact le_rfl
    exact (exp_pos _).le
  apply (hslab.trans (exponent w)).trans
  rw [sub_eq_add_neg,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hh := lost_large s hη hr h
  have h₂ : exp (-tax w) ≤ exp (-(η^2/24)*s.card) := exp_le_exp.mpr (by linarith only [hh])
  linarith only [h₂,hlarge ho,mul_pos he hu]

/-- The error is uniform in the row, the ambient dimension and the atom. -/
theorem all_atom_limit (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k →
    ∀ {n : ℕ} (s : Finset (Fin n)), s.card=k → ∀ (w : Vec n) (J : ℝ),
      slab s 1 J (fun x => exp (lin w x)) ≤ exp (normSq w/2)*((1+ε)*u k) := by
  filter_upwards [odd_atom_limit he] with k hk ho n s hs w J
  by_cases h : ∃ x, plain s x = J
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨l,hl⟩ := block_parity s (fun _ => 1) x
    have hodd : Odd s.card := hs.symm ▸ ho
    obtain ⟨j,hj⟩ := hodd
    have heq : plain s x = 2*(((l:ℤ)-j-1:ℤ):ℝ)+1 := by
      rw [plain_block,hl,hj]
      push_cast
      ring
    rw [heq]
    exact hk ho s hs w _
  push Not at h
  have := u_pos ho.pos
  simp only [slab, one_mul, if_neg (h _), E_const]
  positivity

theorem atom_limit (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k →
    ∀ {n : ℕ} (s : Finset (Fin n)), s.card=k → ∀ w : Vec n,
      slab s 1 1 (fun x => exp (lin w x)) ≤ exp (normSq w/2)*((1+ε)*u k) := by
  filter_upwards [all_atom_limit he] with k hk ho n s hs w
  exact hk ho s hs w 1

end SmallCaps.RowSharp
