import SmallCaps.Expansions

/-! Local estimates for the proposed exclusion theorem in REVIEW.md.
WidthTheorem proves WidthExclusion conditionally on two analytic inputs. -/
noncomputable section
namespace SmallCaps
open Real Finset

variable {n : ℕ} {s : Finset (Fin n)} {a : Vec n} {h : ℝ} {f : Cube n → ℝ}

/-- On a unit row and nonempty support, the squared Euclidean distance
to the closest signed flat unit vector on that support. -/
def flatDistanceSq (a : Vec n) (s : Finset (Fin n)) : ℝ :=
  2 * (1 - mass s a / √(s.card:ℝ))

theorem flatDistanceSq_eq (ha : normSq a = 1) (hk : 0 < s.card) :
    flatDistanceSq a s = normSq (remainder a s (1 / √(s.card:ℝ))) := by
  have hk' : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hk
  have he : (s.card:ℝ) * (1 / √(s.card:ℝ)) ^ 2 = 1 := by
    rw [div_pow, one_pow, sq_sqrt hk'.le]
    field_simp
  unfold normSq at ha ⊢
  simp only [remainder,sub_sq,sq_abs,mul_ite,mul_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_add_distrib,sum_sub_distrib,sum_ite_mem,univ_inter,ha,
    sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,he]
  unfold flatDistanceSq mass
  ring

/-- The local estimate with the exact loss in distance to the unit flat. -/
theorem joint_loss (ha : normSq a = 1) (hn : Near a s h) (hf : bounded f) :
    E (fun x => f x * lin a x) + M s.card / 4 * flatDistanceSq a s +
      h / 2 * E (fun x => |f x - sg (block s a x)|) ≤ M s.card := by
  have hpos := sqrt_pos_of_pos (Nat.cast_pos.mpr hn.odd.pos : (0:ℝ) < s.card)
  have he : M s.card / 4 * flatDistanceSq a s =
      (M s.card - mass s a * u s.card) / 2 := by
    unfold flatDistanceSq M
    field_simp
    ring
  rw [he]
  linarith only [(finite_stability ha hn hf).1]

/-- Missing either neighbourhood costs at least M_k/(16k) on a near block. -/
theorem exclusion_loss (ha : normSq a = 1) (hn : Near a s h) (hf : bounded f)
    (hout : 1 / (4 * (s.card:ℝ)) ≤ flatDistanceSq a s ∨
      u s.card / 2 ≤ E (fun x => |f x - sg (block s a x)|)) :
    E (fun x => f x * lin a x) ≤ M s.card - M s.card / (16 * (s.card:ℝ)) := by
  have hk : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hn.odd.pos
  have hp := M_pos hn.odd.pos
  have hh := hn.pos
  rcases hout with hout|hout
  · have hz : 0 ≤ E (fun x => |f x - sg (block s a x)|) := by unfold E; positivity
    have hcost : M s.card / (16 * (s.card:ℝ)) ≤ M s.card / 4 * flatDistanceSq a s := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ M s.card / 4))
      exact le_of_eq (by ring)
    linarith only [hcost, joint_loss ha hn hf, mul_nonneg hh.le hz]
  have hk' : 1 ≤ (s.card:ℝ) := by exact_mod_cast hn.odd.pos
  have hl : 1 ≤ 2 * √(s.card:ℝ) * h := by
    apply (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ 2 * √(s.card:ℝ) * h)).mp
    rw [mul_pow, mul_pow, sq_sqrt hk.le]
    linarith only [hn.small, residual_energy ha hn,
      mul_le_mul_of_nonneg_right hk' (sq_nonneg h)]
  have hu := u_pos hn.odd.pos
  have hcost : M s.card / (16 * (s.card:ℝ)) ≤ h / 2 * (u s.card / 2) := by
    have hs := sqrt_pos_of_pos hk
    have he : M s.card / (16 * (s.card:ℝ)) = u s.card / (16 * √(s.card:ℝ)) := by
      rw [M]
      field_simp
      simp [sq_sqrt hk.le]
    rw [he]
    field_simp
    linarith only [hl]
  obtain ⟨h₁,h₂⟩ := finite_stability ha hn hf
  have hz : 0 ≤ normSq (remainder a s h) := by unfold normSq; positivity
  linarith only [h₁,h₂,mul_nonneg hp.le hz,hcost,
    mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ h/2)]

def omitted (m j k : ℕ) : Prop := m+2 ≤ k ∧ k < j ∧ Odd k

def outsideK (m j : ℕ) (a : Vec n) : Prop :=
  ∀ s : Finset (Fin n), omitted m j s.card → 1 / (4 * (s.card:ℝ)) ≤ flatDistanceSq a s

def outsideF (m j : ℕ) (f : Cube n → ℝ) : Prop :=
  ∀ s : Finset (Fin n), omitted m j s.card → ∀ d : Vec n,
    u s.card / 2 ≤ E (fun x => |f x - sg (block s d x)|)

def outsideKset (m j : ℕ) (b : ℝ) : Set ℝ :=
  {v | ∃ n, ∃ a : Vec n, unitCap a b ∧ outsideK m j a ∧ moment a = v}

def outsideFset (m j : ℕ) (θ : ℝ) : Set ℝ :=
  {v | ∃ n, ∃ f : Cube n → ℝ, boolean f ∧ cap (coeff f) θ ∧ outsideF m j f ∧ W f = v}

/-- Proposed strengthening, with j = m + 2 + 2r. No proof assumed. -/
def WidthExclusion : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → ∀ r : ℕ, (r:ℝ) ≤ α * m →
    let j := m+2+2*r
    (∀ b : ℝ, Kinterval m b →
      IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
      (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
      ∀ {n : ℕ} (a : Vec n), unitCap a b → outsideK m j a →
        (moment a = max (M j) (G m b) ↔ flat j a ∧ G m b ≤ M j)) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      ∀ t : ℝ, slope m θ t →
        IsLUB (outsideFset m j θ) (max (V j) (J m θ t)) ∧
        (max (V j) (J m θ t) ∈ outsideFset m j θ ↔ J m θ t ≤ V j) ∧
        ∀ {n : ℕ} (f : Cube n → ℝ), boolean f → cap (coeff f) θ → outsideF m j f →
          (W f = max (V j) (J m θ t) ↔ majority j f ∧ J m θ t ≤ V j))

end SmallCaps
