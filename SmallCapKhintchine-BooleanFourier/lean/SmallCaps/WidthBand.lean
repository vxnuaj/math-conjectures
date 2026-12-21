import SmallCaps.Exclusion

/-! Control of the odd-walk gap when several consecutive widths are excluded. -/
noncomputable section
namespace SmallCaps
open Real Finset

variable {m j k n : ℕ} {ε : ℝ}

theorem M_antitone_odd (hm : Odd m) (hj : Odd j) (le : m ≤ j) : M j ≤ M m := by
  rcases le.eq_or_lt with rfl|h
  · exact le_rfl
  exact (M_strict hm hj h).le

theorem u_antitone_odd (hm : Odd m) (hj : Odd j) (le : m ≤ j) : u j ≤ u m := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hm.pos : (0:ℝ) < m))
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr le))
    (u_pos hj.pos).le).trans (M_antitone_odd hm hj le)

theorem odd_shift (ho : Odd m) (d : ℕ) : Odd (m+2*d) := by
  obtain ⟨l,hl⟩ := ho
  exact ⟨l+d,by omega⟩

theorem walk_gap_steps (ho : Odd m) (d : ℕ) :
    (V m - V (m+2*d)) * (m:ℝ)^2 ≤ d * V m := by
  induction d with
  | zero => simp
  | succ d ih =>
    let k := m+2*d
    have hk : Odd k := odd_shift ho d
    have ha : V k ≤ V m := (sq_le_sq₀ (M_pos hk.pos).le (M_pos ho.pos).le).mpr
      (M_antitone_odd ho hk (by unfold k; omega))
    have ht : V (k+2) ≤ V k := (sq_le_sq₀ (M_pos (by omega : 0 < k+2)).le
      (M_pos hk.pos).le).mpr (M_step hk).le
    have hmk : (m:ℝ) ≤ k := Nat.cast_le.mpr (by unfold k; omega)
    have hs : (m:ℝ)^2 ≤ ((k:ℝ)+1)^2 := by gcongr; linarith
    have hw := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht)
    rw [show m+2*(d+1) = k+2 by unfold k; omega,Nat.cast_succ]
    change (V m - V k) * (m:ℝ)^2 ≤ d * V m at ih
    linarith only [ih,hw,V_step hk,ha]

structure Band (m j : ℕ) (ε : ℝ) : Prop where
  left : Odd m
  right : Odd j
  order : m+2 ≤ j
  pos : 0 < ε
  small : ε ≤ 1/1000
  span : (j:ℝ) ≤ (1+ε)*m
  gap : V m - V j ≤ ε * u m^2

theorem band_of_span (ho : Odd m) (he : 0 < ε) (hs : ε ≤ 1/1000) (r : ℕ)
    (hw : ((m+2+2*r : ℕ):ℝ) ≤ (1+ε)*m) : Band m (m+2+2*r) ε := by
  have e : m+2+2*r = m+2*(r+1) := by omega
  refine ⟨ho, e.symm ▸ odd_shift ho (r+1), by omega, he, hs, hw, ?_⟩
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have h : ((r+1:ℕ):ℝ) ≤ ε*m := by push_cast at hw ⊢; linarith
  have hh := walk_gap_steps ho (r+1)
  rw [← e] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  apply hh.trans
  apply le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg (M m)))
  rw [← V, V_formula m]
  exact le_of_eq (by ring)

namespace Band

variable (w : Band m j ε)
include w

theorem one : (1:ℝ) ≤ m := by exact_mod_cast w.left.pos

theorem span_two : (j:ℝ) ≤ 2*m :=
  w.span.trans (mul_le_mul_of_nonneg_right (by linarith only [w.small]) (by positivity))

theorem lower : ((m:ℝ)-ε)*u m^2 ≤ V j := by
  have h := w.gap
  rw [V_formula m] at h
  linarith only [h]

theorem omitted_gap (hk : omitted m j k) : M k - M k / (16*(k:ℝ)) < M j := by
  have hkm := M_antitone_odd w.left hk.2.2 (by have := hk.1; omega)
  have hjk := M_strict hk.2.2 w.right hk.2.1
  have hkp := M_pos hk.2.2.pos
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk.2.2.pos
  have h1 : V k - V j ≤ ε*u m^2 :=
    by
      have he : V k ≤ V m := (sq_le_sq₀ hkp.le (M_pos w.left.pos).le).mpr hkm
      linarith only [he,w.gap]
  have h2 : 16*(k:ℝ)*ε < (m:ℝ)-ε := by
    have hl : (k:ℝ) ≤ 2*m := (Nat.cast_le.mpr hk.2.1.le).trans w.span_two
    linarith only [mul_le_mul_of_nonneg_left w.small hkr.le,hl,w.one,w.small]
  have h3 : 16*(k:ℝ)*(V k - V j) < V j := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 16*k)).trans_lt ?_
    rw [←mul_assoc]
    exact (mul_lt_mul_of_pos_right h2 (sq_pos_of_pos (u_pos w.left.pos))).trans_le w.lower
  rw [sub_lt_comm,lt_div_iff₀ (by positivity : (0:ℝ) < 16*k)]
  apply lt_of_mul_lt_mul_right _ hkp.le
  unfold V at h3
  linarith only [h3,(sq_lt_sq₀ (M_pos w.right.pos).le hkp.le).mpr hjk,
    mul_nonneg (show (0:ℝ) ≤ 16*k by positivity)
      (mul_nonneg (M_pos w.right.pos).le (sub_nonneg.mpr hjk.le))]

end Band
end SmallCaps
