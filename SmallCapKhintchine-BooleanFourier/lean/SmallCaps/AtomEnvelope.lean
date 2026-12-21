import SmallCaps.SharpAtom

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

theorem half_normal (hp : 0 < B) :
    Grid.avg (QI.normal B 0) ≤ B*√(2/π) := by
  obtain ⟨hi,he⟩ := QI.normal_int hp 0
  have h := Tilt.full_bound (neg_le_self (show 0 ≤ π/2 by positivity))
    hi (fun t => (QI.normal_pos B 0 t).le)
  have hn := intervalIntegral.integral_comp_neg (a:=0) (b:=π/2) (QI.normal B 0)
  have hh (t : ℝ) : QI.normal B 0 (-t) = QI.normal B 0 t := by simp [QI.normal,QI.env,neg_div]
  rw [he,← intervalIntegral.integral_add_adjacent_intervals
    (b:=0) hi.intervalIntegrable hi.intervalIntegrable] at h
  simp only [hh,neg_zero] at hn
  rw [← hn] at h
  have hm : Tilt.mass0 = π*√(2/π) := by
    apply (sq_eq_sq₀ Tilt.mass0_pos.le (by positivity)).mp
    rw [Tilt.mass0_sq,mul_pow,sq_sqrt (by positivity)]
    field_simp
  rw [Grid.avg,div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  rw [hm] at h
  linarith only [h]

theorem scaled_atom (ho : Odd k) (hη : η < 1) :
    Grid.avg (QI.normal (1/((1-η)*√(k:ℝ))) 0) ≤ u k/(1-η) := by
  have hc : 0 < 1-η := sub_pos.mpr hη
  have := ho.pos
  apply (half_normal (by positivity)).trans
  have h₁ := (walk_enclosure ho).1
  have h₂ : 1 ≤ lowWalk k := by unfold lowWalk; exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (by positivity : 0 ≤ √(2/π)) h₂).trans h₁
  unfold M at h
  field_simp
  linarith only [h]

theorem sine_window (hp : 0 < η) (_hr : η ≤ 1/2) (ht : t ∈ Grid.arc) :
    (1-η)*min (t^2) η ≤ sin t^2 := by
  have h₀ : 0 < t := ht.1
  rcases le_total (t^2) η with h|h
  · rw [min_eq_left h]
    linarith only [Tilt.sin_sq_lower t,mul_le_mul_of_nonneg_right h (sq_nonneg t),
      pow_nonneg h₀.le 4]
  rw [min_eq_right h]
  have h' : √η ≤ t := (sqrt_le_iff.mpr ⟨h₀.le,h⟩)
  have h₁ : 0 ≤ sin (√η) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith only [h',ht.2,pi_pos])
  apply le_trans _ (pow_le_pow_left₀ h₁
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [sqrt_nonneg η,pi_pos]) ht.2.le h') 2)
  have h₂ := Tilt.sin_sq_lower (√η)
  rw [show √η^4=(√η^2)^2 by ring,sq_sqrt hp.le] at h₂
  linarith only [h₂,sq_nonneg η]

theorem atom_point_at (J : ℝ) (hp : 0 < η) (hr : η ≤ 1/2) (ht : t ∈ Grid.arc)
    (hd : ∑ i ∈ s, d i^2 ≤ η*s.card) (hs : 0 < s.card) :
    E (fun x => exp (lin d x)*cos ((plain s x-J)*t)) ≤ exp (normSq d/2)*
      (QI.normal (1/((1-η)*√(s.card:ℝ))) 0 t + exp (-(η/8)*s.card)) := by
  have he : 0 < 1-η := by linarith
  have h₁ := mul_le_mul (show (1-η)*s.card ≤ s.card-(∑ i ∈ s, d i^2) by linarith only [hd])
    (sine_window hp hr ht) (mul_nonneg he.le (le_min (sq_nonneg t) hp.le)) (by linarith only [hd,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) s.card) (by linarith : η ≤ 1)])
  apply (mixed_atom_at d s t J).trans
  rw [mul_add,← exp_add,QI.normal_zero,QI.env,one_div,div_inv_eq_mul,← exp_add]
  rcases le_total (t^2) η with h|h
  · rw [min_eq_left h] at h₁
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp,mul_pow,mul_pow,sq_sqrt (by positivity)]
    linarith only [h₁]
  rw [min_eq_right h] at h₁
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [exp_le_exp]
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
    (by linarith : 1/2 ≤ 1-η) 2
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ η*s.card)]

theorem atom_point (hp : 0 < η) (hr : η ≤ 1/2) (ht : t ∈ Grid.arc)
    (hd : ∑ i ∈ s, d i^2 ≤ η*s.card) (hs : 0 < s.card) :
    E (fun x => exp (lin d x)*cos ((plain s x-1)*t)) ≤ exp (normSq d/2)*
      (QI.normal (1/((1-η)*√(s.card:ℝ))) 0 t + exp (-(η/8)*s.card)) := atom_point_at 1 hp hr ht hd hs

theorem atom_bound_at (p : ℤ) (ho : Odd s.card) (hp : 0 < η) (hr : η ≤ 1/2)
    (hd : ∑ i ∈ s, d i^2 ≤ η*s.card) :
    Slice.slab s 1 (2*(p:ℝ)+1) (fun x => exp (lin d x)) ≤
      exp (normSq d/2)*(u s.card/(1-η)+exp (-(η/8)*s.card)) := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr ho.pos
  have he : 0 < 1-η := by linarith
  let B := 1/((1-η)*√(s.card:ℝ))
  have hg : Grid.Law (QI.normal B 0) (Grid.avg (QI.normal B 0)) :=
    ⟨Grid.intg_of_cont (by unfold QI.normal QI.env; fun_prop),rfl⟩
  exact ((atom_law_at ho d p).le ((hg.add (Grid.constant _)).mul _) (fun _ ht =>
    atom_point_at _ hp hr ht hd ho.pos)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (scaled_atom ho (by linarith only [hr] : η < 1)) _) (exp_pos _).le)

theorem atom_bound (ho : Odd s.card) (hp : 0 < η) (hr : η ≤ 1/2)
    (hd : ∑ i ∈ s, d i^2 ≤ η*s.card) :
    Slice.slab s 1 1 (fun x => exp (lin d x)) ≤
      exp (normSq d/2)*(u s.card/(1-η)+exp (-(η/8)*s.card)) := by
  simpa using atom_bound_at 0 ho hp hr hd

end SmallCaps.RowSharp
