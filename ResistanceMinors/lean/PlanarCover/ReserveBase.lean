module
public import PlanarCover.ReserveCost
public import PlanarCover.ReserveOpt
/-! An arbitrary connected base on at most k vertices and an
injectively charged list of extra conductances. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Bands
variable {V : Type} [Fintype V] [DecidableEq V] {d : Net V}
    {r : V → ℕ} {s k : ℕ} {a b : V}

private lemma extra_cost (w : ℕ → ℕ) (s : ℕ) (p : ∀ j, j ≤ s+4 → 0 < w j)
    (l : w 0 = 2) (r : w (s+4) = 2) :
    2/outer w s + (s:ℚ)^3/(middle w s)^2 ≤ ∑ i ∈ range (s+4), Bands.step w i := by
  have a : (0:ℚ) < w 1 := by exact_mod_cast p 1 (by omega)
  have b : (0:ℚ) < w (s+3) := by exact_mod_cast p (s+3) (by omega)
  have e : 2/outer w s ≤ Bands.step w 0 + Bands.step w (s+3) := by
    simp only [outer,Bands.step,l,show s+3+1=s+4 from rfl,r]
    push_cast
    field_simp
    linarith only [sq_nonneg ((w 1:ℚ) - w (s+3))]
  rw [split_sum]
  have g (i) : 0 ≤ Bands.step w i := by unfold Bands.step; positivity
  linarith only [e,middle_cost w s p,g 1,g (s+2)]

omit [Fintype V] [DecidableEq V] in
private lemma extra_total (hi : ∀ v, r v ≤ s+4) (l : extra d r 0 = 2)
    (h : extra d r (s+4) = 2) :
    outer (extra d r) s + middle (extra d r) s = (d.live.card:ℚ)+s+1 := by
  have tot : (∑ i ∈ range (s+1+4), extra d r i) = d.live.card + (s+1+4) := by
    simp only [extra,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    exact congrArg (· + _) (cellSize_total d hi)
  rw [split_sum,l,h] at tot
  have u := congrArg Nat.cast (α := ℕ) (β := ℚ) tot
  unfold outer middle
  push_cast at u
  linarith only [u]

omit [Fintype V] in
private lemma clip {r : V → ℕ} (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1)
    (gap : r a = r b+(s+4)) :
    ∃ j : V → ℕ, (∀ u, j u = s+4 ↔ u = a) ∧ (∀ u, j u = 0 ↔ u = b) ∧
      (∀ u, j u ≤ s+4) ∧ (∀ u v, v ∈ d.G u → j u ≤ j v+1) := by
  have ne : a ≠ b := by rintro rfl;omega
  let j := fun u => if u = a then s+4 else if u = b then 0
    else max 1 (min (s+3) (r u-r b))
  refine ⟨j,?_,?_,?_,?_⟩
  · intro u
    by_cases t : u = a
    · simp [j,t]
    simp only [j,if_neg t,iff_false_intro t,iff_false]
    split <;> omega
  · intro u
    by_cases t : u = b
    · simp [j,t,ne.symm]
    by_cases f : u = a <;> simp [j,f,t,ne]
  · intro u;unfold j;split_ifs <;> omega
  intro u v h
  have := lip u v h
  have := lip v u ((d.sym _ _).mp h)
  unfold j
  split_ifs <;> subst_vars <;> omega

lemma short_base (p : V → V) (l : List V) (j : l.Nodup)
    (size : d.live.card ≤ k) (ed : ∀ u ∈ l.toFinset, p u ∈ d.G u)
    (ha : a ∈ d.live) (ne : a ≠ b) :
    ∃ f, (4:ℝ) ≤ allowance k * price d (stars p l) f a b := by
  let u := fun x => if x = a then 1 else 0
  have hi (v) : u v ≤ 1 := by unfold u;split <;>omega
  obtain ⟨f,t⟩ := base_price (r := u) (a := a) (b := b) (by simp [u])
    (by simp [u,ne.symm]) hi (fun x y _ => (hi x).trans (by omega)) p j ed
  have h1 : cellSize d u 1 = 1 := cellSize_one ha 1 (by simp [u] )
  have h0 : cellSize d u 0+1 ≤ k := by
    have := cellSize_total d hi
    rw [sum_range_succ,sum_range_one,h1] at this
    omega
  rw [sum_range_one,Bands.step] at t
  simp only [extra,h1,Nat.cast_add,Nat.cast_one] at t
  have a0 : (0:ℚ) < (cellSize d u 0+1:ℚ)*(1+1) := by positivity
  have np := lt_of_lt_of_le (one_div_pos.mpr a0) t
  rw [div_le_iff₀ a0] at t
  have g : (1:ℚ) ≤ price d (stars p l) f a b * (k * 2:ℚ) := by
    have hh : (cellSize d u 0:ℚ)+1 ≤ k := by exact_mod_cast h0
    linarith only [t,mul_le_mul_of_nonneg_left hh np.le]
  have gg := (Rat.cast_le (K := ℝ)).mpr g
  push_cast at gg
  have z : (0:ℝ) ≤ price d (stars p l) f a b := by exact_mod_cast np.le
  exact ⟨f,by linarith only [gg,mul_le_mul_of_nonneg_right (allowance_lower k) z]⟩

theorem base_controls (hk : 1 ≤ k) (d : Net V) (p : V → V) (l : List V) (j : l.Nodup)
    (size : d.live.card ≤ k) (ed : ∀ u ∈ l.toFinset, p u ∈ d.G u) :
    Controls d (stars p l) (allowance k) := by
  intro r lip a ha b hb
  by_cases t : r a ≤ r b
  · exact ⟨fun _ => 0,by simpa only [price_zero,Rat.cast_zero,mul_zero] using
      (sub_nonpos.mpr (show (r a:ℝ) ≤ r b by exact_mod_cast t))⟩
  by_cases m : r a ≤ r b+4
  · obtain ⟨f,g⟩ := short_base p l j size ed ha (b := b) (by rintro rfl; omega)
    exact ⟨f,le_trans (sub_le_iff_le_add'.mpr (by exact_mod_cast m)) g⟩
  let s := r a-r b-4
  have gap : r a = r b + (s+4) := by unfold s; omega
  obtain ⟨q,qa,qb,hi,ql⟩ := clip lip gap
  have A := (qa a).mpr rfl
  have B := (qb b).mpr rfl
  have lo : s+1 ≤ k := by
    have z : (∑ _i ∈ range (s+4+1), (1:ℕ)) ≤ ∑ i ∈ range (s+4+1), cellSize d q i :=
      sum_le_sum fun i h => cellSize_full ha hb A B ql i (Nat.le_of_lt_succ (mem_range.mp h))
    rw [cellSize_total d hi,sum_const,card_range,smul_eq_mul,mul_one] at z
    omega
  let w := extra d q
  have wl : w 0 = 2 := by simp [w,extra,cellSize_one hb 0 qb]
  have wh : w (s+4) = 2 := by simp [w,extra,cellSize_one ha _ qa]
  have wp (i) : 0 < w i := Nat.succ_pos _
  have x : 0 < outer w s := by
    have : (0:ℚ) < w 1 := by exact_mod_cast wp 1
    unfold outer
    positivity
  have y := middle_pos w s (wp 2)
  obtain ⟨f,tg⟩ := base_price A B hi ql p j ed
  have zz := (Rat.cast_le (K := ℝ)).mpr ((extra_cost w s (fun i _ => wp i) wl wh).trans tg)
  have te := congrArg (Rat.cast : ℚ → ℝ) (extra_total hi wl wh)
  push_cast at zz te
  have h := allowance_opt hk ((Rat.cast_pos (K := ℝ)).mpr x) ((Rat.cast_pos (K := ℝ)).mpr y)
    (Nat.cast_nonneg s) zz (by
      change (outer (extra d q) s:ℝ) + _ ≤ _
      rw [te]
      gcongr) (by exact_mod_cast lo)
  refine ⟨f,?_⟩
  rw [gap];push_cast
  linarith only [h]

end Cover.Voltage.Strip
