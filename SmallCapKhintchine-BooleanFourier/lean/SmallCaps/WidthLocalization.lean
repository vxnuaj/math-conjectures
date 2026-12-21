import SmallCaps.WidthBand

/-! Localization at a lower benchmark, followed by selection of a width. -/
noncomputable section
namespace SmallCaps
open Real Finset

variable {m j n : ℕ} {ε : ℝ} {a : Vec n} {s : Finset (Fin n)} {h : ℝ}

/-- Allow the reference plateau to move a small fraction of the width. -/
def BandRigidity : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ {m j : ℕ} {ε : ℝ}, m₀ ≤ m → ε ≤ η →
    Band m j ε → ∀ {n : ℕ} (a : Vec n), normSq a = 1 → cap a (u m / M j) →
      M j ≤ moment a → ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h

theorem Band.cap_bound (w : Band m j ε) :
    (u m / M j)^2 ≤ (1+4*ε)/(j:ℝ) := by
  have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr w.right.pos
  have he := w.pos
  have hp := M_pos w.right.pos
  have h : (j:ℝ) ≤ (1+4*ε)*(m-ε) := by
    nlinarith only [w.span, mul_le_mul_of_nonneg_left w.one he.le,
      mul_le_mul_of_nonneg_left w.small he.le, he]
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hp) hj, ← V]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (u m)),
    mul_le_mul_of_nonneg_left w.lower (show 0 ≤ 1+4*ε by positivity)]

theorem band_rigidity_of_endpoint (hep : PositiveEndpoint) : BandRigidity := by
  obtain ⟨δ,hd,hpeak⟩ := hep (1/1000000) (by norm_num)
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (2/δ)
  refine ⟨δ/4,by positivity,m₀,?_⟩
  intro m j ε hm he w n a ha hc hv
  have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr w.right.pos
  have hmj : (2:ℝ) / δ ≤ j := hm₀.le.trans
    (Nat.cast_le.mpr (hm.trans (by have := w.order; omega)))
  let b := (u m / M j)^2
  have hq : fourth a ≤ b := fourth_cap ha hc
  have hb : b ≤ δ := by
    refine w.cap_bound.trans ((div_le_iff₀ hj).mpr ?_)
    linarith only [(div_le_iff₀ hd).mp hmj,w.small]
  have hL : (1-4*ε)*b ≤ normalizedError (moment a) := by
    apply le_trans _ ((odd_lower w.right).trans (show normalizedError (M j) ≤
        normalizedError (moment a) by unfold normalizedError; gcongr))
    apply le_trans (mul_le_mul_of_nonneg_left w.cap_bound (by linarith only [w.small] : 0 ≤ 1-4*ε))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) hj.le
  obtain ⟨hu,hi⟩ := hpeak a ha (hq.trans hb)
  have hq0 : 0 ≤ fourth a := by unfold fourth; positivity
  have hb0 := hq0.trans hq
  have hδ : (1-δ)*fourth a ≤ normalizedError (moment a) := by
    apply le_trans _ hL
    exact (mul_le_mul_of_nonneg_right (by linarith only [he] : 1-δ ≤ 1-4*ε) hq0).trans
      (mul_le_mul_of_nonneg_left hq (by linarith only [w.small]))
  obtain ⟨r,hr,hr',p,hp,hd'⟩ := hi hδ
  have hb' : b ≤ 2*r^2 := by
    linarith only [hL,hu,hr',sq_nonneg r,mul_le_mul_of_nonneg_right w.small hb0]
  exact round_block hc hr hb' p hp hd'

theorem Band.near_size (w : Band m j ε) (ha : normSq a = 1)
    (hc : cap a (u m / M j)) (hn : Near a s h) : s.card = m ∨ m+2 ≤ s.card := by
  by_contra! hno
  have hk : s.card + 2 ≤ m := by
    obtain ⟨i,hi⟩ := hn.odd
    obtain ⟨l,hl⟩ := w.left
    omega
  have hk' : (s.card:ℝ)+2 ≤ m := by exact_mod_cast hk
  have hkp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hn.odd.pos
  have hcap := active_cap s hc
  change mass s a ≤ _ at hcap
  rw [hn.mean] at hcap
  have hp := M_pos w.right.pos
  have hb := (le_div_iff₀ hp).mp (le_of_mul_le_mul_left hcap hkp)
  have hsq := (sq_le_sq₀ (mul_pos hn.pos hp).le (u_pos w.left.pos).le).mpr hb
  rw [mul_pow] at hsq
  have h1 : 1 ≤ (s.card+1:ℝ)*h^2 := by
    linarith only [hn.small,residual_energy ha hn,sq_nonneg h]
  have hv : V j ≤ (m-1:ℝ)*u m^2 := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (M j)),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ (s.card:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hk' (sq_nonneg (u m))]
  exact (not_lt_of_ge (w.lower.trans hv))
    (mul_lt_mul_of_pos_right (by linarith only [w.small]) (sq_pos_of_pos (u_pos w.left.pos)))

def bandCut (m j : ℕ) := (2*M j - M m) / u m

/-- When the near block is long enough, the benchmark forces equality. -/
theorem near_equal {f : Cube n → ℝ} (ha : normSq a = 1) (hf : bounded f)
    (hn : Near a s h) (hj : Odd j) (hle : j ≤ s.card)
    (hp : M j ≤ E (fun x => f x * lin a x)) :
    flat j a ∧ majority j f ∧ E (fun x => f x * lin a x) = M j := by
  have hs := tested (near_test ha hn) hf
  have hz : 0 ≤ E (fun x => |f x - sg (block s a x)|) := by unfold E; positivity
  have hmul := mul_nonneg hn.pos.le hz
  have hu : mass s a * u s.card ≤ M s.card :=
    mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (active_norm s ha)) (u_pos hn.odd.pos).le
  have ek : s.card = j := by
    rcases hle.eq_or_lt with e|e
    · exact e.symm
    linarith only [M_strict hj hn.odd e,hs,hp,hmul,hu]
  rw [ek] at hs hu
  have em : mass s a = √(j:ℝ) := by
    apply mul_right_cancel₀ (u_pos hj.pos).ne'
    change mass s a * u j = M j
    linarith only [hs,hp,hmul,hu]
  have heq := flat_of_mass ha ek (Nat.cast_pos.mpr hj.pos) em
  have hflat : flat j a := ⟨s,ek,heq⟩
  refine ⟨hflat, ⟨a,hflat,?_⟩,by linarith only [hs,hp,hmul,hu]⟩
  have hm : h * E (fun x => |f x - sg (block s a x)|) = 0 := by
    linarith only [hs,hp,hmul,hu]
  have he' := E_zero (fun x => abs_nonneg (f x - sg (block s a x)))
    ((mul_eq_zero.mp hm).resolve_left hn.pos.ne')
  intro x
  rw [lin_flat (Nat.cast_pos.mpr hj.pos) heq]
  exact sub_eq_zero.mp (abs_eq_zero.mp (he' x))

theorem Band.separate {f : Cube n → ℝ} (w : Band m j ε) (ha : normSq a = 1)
    (hc : cap a (u m / M j)) (hf : bounded f)
    (hp : M j ≤ E (fun x => f x * lin a x)) (hn : Near a s h)
    (hout : outsideK m j a ∨ outsideF m j f) :
    (flat j a ∧ majority j f ∧ E (fun x => f x * lin a x) = M j) ∨
      (s.card = m ∧ bandCut m j ≤ mass s a) := by
  rcases w.near_size ha hc hn with he|he
  · right
    have l := tested (near_test ha hn) hf
    rw [he] at l
    have hz : 0 ≤ E (fun x => |f x - sg (block s a x)|) := by unfold E; positivity
    refine ⟨he,(div_le_iff₀ (u_pos w.left.pos)).mpr ?_⟩
    linarith only [l,hp,mul_nonneg hn.pos.le hz]
  left
  rcases lt_or_ge s.card j with hk|hk
  · have hq : omitted m j s.card := ⟨he,hk,hn.odd⟩
    exact ((w.omitted_gap hq).not_ge (hp.trans (exclusion_loss ha hn hf
      (hout.imp (fun H => H s hq) (fun H => H s hq a))))).elim
  exact near_equal ha hf hn w.right hk hp

end SmallCaps
