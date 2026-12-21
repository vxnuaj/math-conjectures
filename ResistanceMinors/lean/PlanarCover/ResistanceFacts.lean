module
public import PlanarCover.RealClass
public import PlanarCover.MinorPacking

/-! Endpoint conventions in the resistance paper. The comparison is
over **ordered** pairs. Balls grow out from the second vertex. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Sum

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {a b : V}

lemma ball_add {u : V} {m n : ℕ} (i : a ∈ ball G u m) (j : u ∈ ball G b n) :
    a ∈ ball G b (n + m) := by
  classical
  induction m generalizing a with
  | zero => rwa [zero_ball i,Nat.add_zero]
  | succ m ih =>
    rw [ball.eq_2] at i
    rw [← Nat.add_assoc]
    rcases mem_union.mp i with h|h
    · exact larger G b _ (ih h)
    obtain ⟨v,w,e⟩ := (mem_filter.mp h).2
    exact absorb G _ (ih w) e

lemma ball_symm (sc : SimpleConnected G) {m : ℕ} (i : a ∈ ball G b m) :
    b ∈ ball G a m := by
  classical
  induction m generalizing a with
  | zero => rw [zero_ball i]; exact center _ _ _
  | succ m ih =>
    rw [ball.eq_2] at i
    rcases mem_union.mp i with h|h
    · exact larger G a _ (ih h)
    obtain ⟨v,w,e⟩ := (mem_filter.mp h).2
    rw [Nat.add_comm]
    exact ball_add (ih w) (absorb G 0 (center G a 0) ((sc.2.1 _ _).mp e))

theorem distance_symm (sc : SimpleConnected G) (u v : V) :
    distance G u v = distance G v u := by
  apply le_antisymm
  · exact le_of_not_gt fun h => (far_iff sc).mpr h (ball_symm sc (distance_mem sc _ _))
  · exact le_of_not_gt fun h => (far_iff sc).mpr h (ball_symm sc (distance_mem sc _ _))

theorem resistance_le_distance (sc : SimpleConnected G) (ne : a ≠ b) :
    resistance G a b ≤ (distance G a b : ℝ) := by
  let d := distance G a b
  have hq : (0 : ℚ) < d := by exact_mod_cast distance_pos sc ne
  have hr : (0 : ℝ) < d := by exact_mod_cast distance_pos sc ne
  have l := lower_capacity (G := G) ne (K := 2/d) (by
    intro g ha hb
    have e := distance_upper G sc.2.1 g a b d (distance_mem sc a b)
    rw [ha,hb] at e
    apply (div_le_iff₀ hq).mpr
    linarith)
  push_cast at l
  rw [resistance,← one_div,div_le_iff₀ (capacity_pos sc ne)]
  change 1 ≤ (d:ℝ) * capacity G a b
  linarith only [(div_le_iff₀ hr).mp l]

omit [DecidableEq V] in
lemma resistance_self (x : V) : resistance G x x = 0 := by
  have e : unitCosts G x x = ∅ := by
    ext v
    simp only [unitCosts,Set.mem_setOf_eq,Set.notMem_empty,iff_false]
    rintro ⟨f,a,b,_⟩
    linarith
  simp [resistance,capacity,e]

/-- Between the two poles of the obstruction the crude trial is optimal. -/
theorem pole_values {t : ℕ} (ht : 0 < t) :
    distance (bip t) (inl true) (inl false) = 2 ∧
    resistance (bip t) (inl true) (inl false) = 2 / (t:ℝ) := by
  have sc := bip_conn t ht
  constructor
  · have h : inl true ∉ ball (bip t) (inl false) 1 := by
      simp [ball,adj,bip,Links.nb]
    let e : Fin t := ⟨0,ht⟩
    have m := absorb (bip t) 0 (center (bip t) (inl false) 0) (bip_adj t false e)
    have j := absorb (bip t) 1 m ((sc.2.1 _ _).mp (bip_adj t true e))
    exact le_antisymm (le_of_not_gt fun r => (far_iff sc).mpr r j)
      (Nat.succ_le_iff.mpr ((far_iff sc).mp h))
  · let f : Poles t → ℚ := Sum.elim (fun i => if i then 1 else 0) (fun _ => 1/2)
    have hf : E (bip t) f = t := by
      unfold E bip
      rw [Links.sum_inc _ _ (fun _ => by decide)]
      norm_num [f]
    have u := cap_le (G := bip t) (f := f) (a := inl true) (b := inl false) rfl rfl
    rw [hf,Rat.cast_natCast] at u
    have c : capacity (bip t) (inl true) (inl false) = (t:ℝ)/2 := by
      linarith only [u,pole_bound t]
    rw [resistance,c,inv_div]

theorem pole_example {k : ℕ} (hk : 0 < k) : (k:ℝ) ≤ optimum k := by
  have sc := bip_conn k hk
  have ex : Excludes (bip k) (k+1) := excludes_of_thin sc.2.1
    (Bands.small (by simp [Nat.add_comm]))
  have e := attained hk (bip k) sc ex (inl true) (inl false) (by simp)
  rw [(pole_values hk).1,(pole_values hk).2,Nat.cast_ofNat,← mul_div_assoc] at e
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  linarith only [(le_div_iff₀ p).mp e]

theorem exact_optima : optimum 1 = 3/2 ∧ optimum 2 = 5 := by
  constructor
  · have h (c : ℝ) : optimum 1 ≤ c ↔ 3/2 ≤ c :=
      (valid_iff (by decide : 0 < 1)).symm.trans (three_halves_real c)
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  · have h (c : ℝ) : optimum 2 ≤ c ↔ 5 ≤ c :=
      (valid_iff (by decide : 0 < 2)).symm.trans (five_real c)
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end Cover.Voltage
end
