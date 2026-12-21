import SmallCaps.ActiveSplit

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

open Slice Switch

theorem scaled_gaussian (hc : 0 < c) (hc' : c ≤ 1) (hd : normSq d = c^2)
    (hb : 263/60 ≤ b) :
    E (forward d b) ≤ φ (b/c)/b^2 := by
  have hp : 0 < b := by linarith
  have h₀ : b ≤ b/c := by
    rw [le_div_iff₀ hc]; exact mul_le_of_le_one_right hp.le hc'
  let w : Vec n := fun i => c⁻¹*d i
  have hw : normSq w ≤ 1 := by unfold w; rw [tilt_norm,hd,inv_pow,inv_mul_cancel₀ (by positivity)]
  have he : E (forward d b) = c*E (forward w (b/c)) := by
    rw [← E_mul]
    congr 1
    funext x
    unfold forward w
    rw [tilt_lin,mul_max_of_nonneg _ _ hc.le,mul_zero,mul_sub,
      mul_inv_cancel_left₀ hc.ne',mul_div_cancel₀ _ hc.ne']
  have h := (gaussian_bound hw (hb.trans h₀)).trans (premium_squeeze (hp.trans_le h₀).le).2
  have hl : E (forward w (b/c)) ≤ φ (b/c)/((b/c)^2+1) := by
    rw [mul_div_assoc] at h
    linarith only [h]
  rw [he]
  have hn := φ_pos (b/c)
  apply (mul_le_mul_of_nonneg_left hl hc.le).trans
  apply (mul_le_of_le_one_left (by positivity) hc').trans
  exact div_le_div_of_nonneg_left hn.le (by positivity)
    ((pow_le_pow_left₀ hp.le h₀ 2).trans (le_add_of_nonneg_right zero_le_one))

theorem shifted_density (hc : 0 < c) (ht : ℝ) (a : ℝ) :
    φ ((ht-a)/c) ≤ φ ht*exp (ht*a-ht^2*(1-c^2)/2) := by
  rw [φ,φ,div_mul_eq_mul_div,← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  field_simp
  linarith only [sq_nonneg (ht-a-ht*c^2)]

theorem active_condition (ht : 10 ≤ t) (hη : 0 < η) (hr : η ≤ 1/2)
    (hk : (s.card:ℝ) ≤ 16*t^2) (ha : energy s d ≤ η^2/16)
    (hd : normSq d = 1) (x : Cube n) :
    E (forward (part sᶜ d) (t-lin (part s d) x)) ≤
      (φ t/((1-η)*t)^2*exp (-(t^2*energy s d/2))) * exp (t*lin (part s d) x) := by
  let c := √(energy sᶜ d)
  have he := (splits s d).trans hd
  have hp : 0 < t := by linarith
  have hs : 0 < energy sᶜ d := by
    linarith only [pow_le_pow_left₀ hη.le hr 2,ha,he]
  have hc : 0 < c := sqrt_pos_of_pos hs
  have hc' : c ≤ 1 := sqrt_le_one.mpr (by linarith only [he,energy_nn s d])
  have h₁ : normSq (part sᶜ d) = c^2 := by rw [part_norm,sq_sqrt hs.le]
  have h₂ : (1-η)*t ≤ t-lin (part s d) x := by
    linarith only [sparse_head hp hη hk ha x]
  have h₃ : 263/60 ≤ (1-η)*t := by
    linarith only [ht,mul_le_mul_of_nonneg_right hr hp.le]
  have h₄ := shifted_density hc t (lin (part s d) x)
  rw [show 1-c^2 = energy s d by rw [sq_sqrt hs.le]; linarith only [he]] at h₄
  apply (scaled_gaussian hc hc' h₁ (h₃.trans h₂)).trans
  have hx : 0 < (1-η)*t := by linarith only [h₃]
  rw [mul_assoc (φ t/_),← exp_add,show -(t^2*energy s d/2)+t*lin (part s d) x =
    t*lin (part s d) x-t^2*energy s d/2 by ring,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h₄ (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by have := φ_pos t; positivity)
      (by positivity) (pow_le_pow_left₀ hx.le h₂ 2))


theorem small_active {p : ℝ} (hat : ∀ w : Vec n,
    slab s 1 1 (fun x => exp (lin w x)) ≤ exp (normSq w/2)*p) (ht : 10 ≤ t) (hη : 0 < η) (hr : η ≤ 1/2)
    (hk : (s.card:ℝ) ≤ 16*t^2) (ha : energy s d ≤ η^2/16)
    (hd : normSq d = 1) :
    slab s 1 1 (forward d t) ≤
      φ t/((1-η)*t)^2*p := by
  rw [separate]
  let v := fun i => t*part s d i
  have h : normSq v = t^2*energy s d := by unfold v; rw [tilt_norm,part_norm]
  let z := φ t/((1-η)*t)^2
  have hz : 0 ≤ z := div_nonneg (φ_pos _).le (sq_nonneg _)
  have hh : slab s 1 1 (fun x => E (forward (part sᶜ d) (t-lin (part s d) x))) ≤
      z*exp (-(normSq v/2))*slab s 1 1 (fun x => exp (lin v x)) := by
    rw [← slab_smul,h]
    apply slab_mono
    intro x _
    rw [show lin v x=t*lin (part s d) x from tilt_lin _ _ _]
    exact active_condition ht hη hr hk ha hd x
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (hat v) (by positivity :
    0 ≤ z*exp (-(normSq v/2)))).trans
  rw [← mul_assoc,mul_assoc z,← exp_add,neg_add_cancel,exp_zero,mul_one]

end SmallCaps.RowSharp

