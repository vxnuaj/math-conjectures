module
public import PlanarCover.PowerSlab
public import PlanarCover.Bands
public import PlanarCover.Triangle
/-! Matching powers for the optimal resistance comparison on the entire minor-closed class. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Slabs
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {k m j : ℕ} {C : ℝ}

/-- The multiplier is uniform over all finite graphs and all distinct terminal pairs. -/
def valid (k : ℕ) : Set ℝ := {b | ∀ {W : Type} [Fintype W] [DecidableEq W] (H : W → Finset W),
  SimpleConnected H → Excludes H (k+1) → Compared H b}

/-- The index is the largest allowed number of common external neighbours. -/
def optimum (k : ℕ) : ℝ := sInf (valid k)

theorem power_comparison (hk : 0 < k) (pm : 0 < m) (scale : k ≤ m^3) :
    2952*(k:ℝ)*m ∈ valid k := by
  intro V _ _ G sc ex
  have th := thin_of_excludes sc.2.1 ex
  have w : 28*(k:ℚ) ≤ 738*k := by linarith only [Nat.cast_nonneg (α := ℚ) k]
  have t := stack_ratio sc th hk pm w (power_slab ⟨sc.1,sc.2.1⟩ th hk pm scale)
  rw [show 4*(738*(k:ℚ))*m = 2952*k*m by ring] at t
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using real_of_ratio sc t

lemma valid_down (h : C ∈ valid k) (l : j ≤ k) : C ∈ valid j := by
  intro V _ _ G sc ex
  apply h G sc
  apply excludes_of_thin sc.2.1
  intro P Q D a b w t
  exact (thin_of_excludes sc.2.1 ex P Q D a b w t).trans l

lemma valid_nonempty (hk : 0 < k) : (valid k).Nonempty :=
  ⟨_,power_comparison hk hk (Nat.le_self_pow (by decide) k)⟩

lemma valid_low (hk : 0 < k) (h : C ∈ valid k) : 3/2 ≤ C :=
  (three_halves_real C).mp (valid_down h (show 1 ≤ k from hk))

lemma lower_optimum (hk : 0 < k) : 3/2 ≤ optimum k :=
  le_csInf (valid_nonempty hk) fun _ z => valid_low hk z

lemma valid_iff (hk : 0 < k) : C ∈ valid k ↔ optimum k ≤ C := by
  constructor
  · exact fun h => csInf_le ⟨3/2,fun _ v => valid_low hk v⟩ h
  intro l V _ _ G sc ex a b ne
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ (capacity_pos sc ne)]
  apply le_trans _ l
  apply le_csInf (valid_nonempty hk)
  intro p v
  have t := v G sc ex a b ne
  rwa [resistance,← div_eq_mul_inv,le_div_iff₀ (capacity_pos sc ne)] at t

lemma attained (hk : 0 < k) : optimum k ∈ valid k := (valid_iff hk).mpr le_rfl

theorem small_optima : optimum 1 = 3/2 ∧ optimum 2 = 5 := by
  refine ⟨le_antisymm ((valid_iff (by decide : 0 < 1)).mp ?_) (lower_optimum (by decide)),
    le_antisymm ((valid_iff (by decide : 0 < 2)).mp ?_) ?_⟩
  · exact (three_halves_real _).mpr le_rfl
  · exact (five_real _).mpr le_rfl
  · exact (five_real _).mp (attained (by decide : 0 < 2))

lemma least_cube (hk : 0 < k) : ∃ m : ℕ, 0 < m ∧ k ≤ m^3 ∧ m^3 ≤ 8*k := by
  have ex : ∃ m : ℕ, k ≤ m^3 := ⟨k,Nat.le_self_pow (by decide) k⟩
  let m := Nat.find ex
  have h : k ≤ m^3 := Nat.find_spec ex
  have p : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega] at h
    simp at h
    omega
  refine ⟨m,p,h,?_⟩
  by_cases e : m = 1
  · rw [e]; omega
  have l : (m-1)^3 < k := lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
  have a := Nat.pow_le_pow_left (show m ≤ 2*(m-1) by omega) 3
  rw [mul_pow] at a
  linarith only [a,l]

lemma lower_cube (hk : 64 ≤ k) : ∃ u : ℕ, 2 ≤ u ∧ (2*u)^3 ≤ k ∧ k ≤ (2*(2*u))^3 := by
  have ex : ∃ n : ℕ, k < (2*n)^3 := ⟨k+1,lt_of_lt_of_le (by omega : k < 2*(k+1))
    (Nat.le_self_pow (by decide) _)⟩
  let n := Nat.find ex
  have h : k < (2*n)^3 := Nat.find_spec ex
  have p : 3 ≤ n := by
    by_contra! e
    have := Nat.pow_le_pow_left (show 2*n ≤ 4 by omega) 3
    omega
  refine ⟨n-1,by omega,le_of_not_gt (Nat.find_min ex (show n-1 < n by omega)),?_⟩
  exact h.le.trans (Nat.pow_le_pow_left (by omega) 3)

theorem power_lower (hk : 0 < k) : (k:ℝ)^4 ≤ (192*optimum k)^3 := by
  by_cases j : 64 ≤ k
  case neg =>
    have le : (k:ℝ) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
    have w : (288:ℝ) ≤ 192*optimum k := by linarith only [lower_optimum hk]
    exact (pow_le_pow_left₀ (by positivity) le 4).trans
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w 3))
  obtain ⟨u,p,l,t⟩ := lower_cube j
  obtain ⟨sc,ex,a,b,ne,w⟩ := Bands.superlinear u k p l
  have q := attained hk _ sc ex a b ne
  have rs : 0 < resistance (Bands.graph u) a b := inv_pos.mpr (capacity_pos sc ne)
  have g := lt_of_mul_lt_mul_right (w.trans_le q) rs.le
  have z : (k:ℝ) ≤ (2*(2*(u:ℝ)))^3 := by exact_mod_cast t
  calc
    _ ≤ ((2*(2*(u:ℝ)))^3)^4 := pow_le_pow_left₀ (by positivity) z _
    _ = ((2*(2*(u:ℝ)))^4)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [g]) _

theorem power_upper (hk : 0 < k) : optimum k ^ 3 ≤ 5904^3 * (k:ℝ)^4 := by
  obtain ⟨m,mp,s,t⟩ := least_cube hk
  have h := (valid_iff hk).mp (power_comparison hk mp s)
  have z : (m:ℝ)^3 ≤ 8*k := by exact_mod_cast t
  calc
    _ ≤ (2952*(k:ℝ)*m)^3 := pow_le_pow_left₀ (by linarith only [lower_optimum hk]) h 3
    _ = (2952*(k:ℝ))^3*m^3 := mul_pow _ _ _
    _ ≤ (2952*(k:ℝ))^3*(8*k) := mul_le_mul_of_nonneg_left z (by positivity)
    _ = _ := by ring

/-- All indices, with cubes to express the 4/3 power using only integer powers. -/
theorem sharp_order (hk : 0 < k) :
    (∀ C, C ∈ valid k ↔ optimum k ≤ C) ∧
    (k:ℝ)^4 ≤ (192*optimum k)^3 ∧ optimum k ^ 3 ≤ 5904^3 * (k:ℝ)^4 :=
  ⟨fun _ => valid_iff hk,power_lower hk,power_upper hk⟩

end Cover.Voltage
end

