module
public import PlanarCover.ResistanceExamples
public import PlanarCover.ResistanceFlow
public import PlanarCover.ResistanceFront
public import PlanarCover.ResistancePath
public import PlanarCover.ResistanceSeries
public import PlanarCover.ResistanceSlabs
public import PlanarCover.ResistanceStrip
public import PlanarCover.ResistancePacket
public import PlanarCover.ResistanceTree
public import PlanarCover.ResistanceWitness

/-! Statement interface for the paper. F takes the size of the larger
class of the excluded bipartite graph. The marked class takes the
order budget of the base, and M takes the exact order. -/
@[expose] public section
noncomputable section
namespace Cover.RM
open Voltage Filter Topology Asymptotics

def F (t : ℕ) : ℝ := sSup {v : ℝ | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (H : W → Finset W), SimpleConnected H ∧ Excludes H t ∧
    ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)/resistance H x y}

def marked (k : ℕ) : ℝ := sSup {v : ℝ | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (H : W → Finset W), SimpleConnected H ∧ Excludes H (k+1) ∧ Strip.InFamily H k ∧
    ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)/resistance H x y}

def ratios (n : ℕ) : Set ℝ := {v : ℝ | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (H : W → Finset W), Fintype.card W = n ∧ SimpleConnected H ∧
    ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)/resistance H x y}

def M (n : ℕ) := sSup (ratios n)

variable {k n : ℕ}

theorem F_eq (h : 0 < k) : F (k+1) = optimum k := (ratio_supremum h).2

theorem marked_eq (h : 2 ≤ k) : marked k = Strip.familyOpt k :=
  (Strip.family_supremum h).2.2.symm

theorem ratios_eq (n : ℕ) : ratios n = atOrder n := by
  simp only [ratios,atOrder,resistance,div_inv_eq_mul]

theorem M_eq (n : ℕ) : M n = orderOpt n := congrArg sSup (ratios_eq n)

/-- The supremum is the least valid multiplier. -/
theorem sharp (h : 0 < k) (c : ℝ) :
    F (k+1) ≤ c ↔ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G (k+1) → ∀ a b, a ≠ b →
        (distance G a b:ℝ) ≤ c * resistance G a b := by
  rw [F_eq h]
  exact (valid_iff h).symm

theorem bounds (h : 0 < k) :
    (k:ℝ)^(4/3:ℝ)/192 ≤ F (k+1) ∧
    F (k+1) ≤ min (2*(k:ℝ)^2) (5904*(k:ℝ)^(4/3:ℝ)) := by
  rw [F_eq h]
  exact ⟨(power_bounds h).1, le_min (quadratic_real h) (power_bounds h).2⟩

/-- The quantitative comparison in the packet proof, in its t convention. -/
theorem original {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    (sc : SimpleConnected G) {t : ℕ} (ht : 2 ≤ t) (ex : Excludes G t) (a b : V) :
    (distance G a b:ℝ) / (10*((t:ℝ)-1)^5) ≤ resistance G a b := by
  obtain _ | k := t
  · omega
  have hk : 0 < k := by omega
  have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have m := pow_le_pow_right₀ p (show 2 ≤ 5 by decide)
  have u : F (k+1) ≤ 10*(k:ℝ)^5 :=
    ((bounds hk).2.trans (min_le_left ..)).trans
      (by linarith only [m,sq_nonneg (k:ℝ)])
  push_cast
  rw [add_sub_cancel_right,div_le_iff₀ (by positivity),mul_comm]
  by_cases h : a = b
  · subst b
    rw [resistance_self,mul_zero]
    exact_mod_cast (Slabs.within sc).mp (center G a 0)
  exact (sharp hk _).mp u G sc ex a b h

/-- Executive item 3 in the supplied packet gives 12 in place of the
10 in its proof. Both comparisons include equal terminals. -/
theorem executive {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    (sc : SimpleConnected G) {t : ℕ} (ht : 2 ≤ t) (ex : Excludes G t) (a b : V) :
    (distance G a b:ℝ) / (12*((t:ℝ)-1)^5) ≤ resistance G a b := by
  have p : (0:ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t from ht))
  refine le_trans ?_ (original sc ht ex a b)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem theta : (fun k : ℕ => F (k+1)) =Θ[atTop] fun k => (k:ℝ)^(4/3:ℝ) := by
  constructor
  · apply IsBigO.of_bound 5904
    filter_upwards [eventually_ge_atTop 1] with k hk
    have p : 0 ≤ F (k+1) := le_trans (by positivity) (bounds hk).1
    rw [Real.norm_of_nonneg p,Real.norm_of_nonneg (by positivity)]
    exact (bounds hk).2.trans (min_le_right ..)
  apply IsBigO.of_bound 192
  filter_upwards [eventually_ge_atTop 1] with k hk
  have p : 0 ≤ F (k+1) := le_trans (by positivity) (bounds hk).1
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg p]
  linarith only [(bounds hk).1]

theorem marked_upper (h : 2 ≤ k) :
    marked k ≤ (2:ℝ)^(2/3:ℝ)/12 * (k:ℝ)^(4/3:ℝ) + 8*k ∧
    marked k ≤ F (k+1) := by
  rw [marked_eq h,F_eq (by omega),← end_value]
  have q := Strip.family_supremum h
  refine ⟨csSup_le q.1 ?_,q.2.1⟩
  rintro v ⟨V,_,_,G,u,x,y,ne,rfl⟩
  exact u.upper h ne

theorem refined (h : 1600 ≤ k) :
    (2:ℝ)^(2/3:ℝ)/12 * (k:ℝ)^(4/3:ℝ) - 2*k ≤ marked k ∧
    marked k ≤ F (k+1) ∧
    marked k ≤ (2:ℝ)^(2/3:ℝ)/12 * (k:ℝ)^(4/3:ℝ) + 8*k := by
  have w : 2 ≤ k := by omega
  rw [marked_eq w,F_eq (by omega),← end_value]
  exact ⟨(Strip.family_bounds h).1,(Strip.family_supremum w).2.1,(Strip.family_bounds h).2⟩

theorem asymptotics :
    (2:ℝ)^(2/3:ℝ)/12 ≤ liminf (fun k : ℕ => F (k+1)/(k:ℝ)^(4/3:ℝ)) atTop ∧
    Tendsto (fun k : ℕ => marked k/(k:ℝ)^(4/3:ℝ)) atTop (𝓝 ((2:ℝ)^(2/3:ℝ)/12)) := by
  constructor
  · refine minor_liminf.trans (le_of_eq (liminf_congr ?_))
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [F_eq hk]
  rw [← end_value]
  apply Strip.family_limit.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [marked_eq hk]

theorem small : F 2 = 3/2 ∧ F 3 = 5 :=
  ⟨(F_eq (by decide : 0 < 1)).trans exact_optima.1,(F_eq (by decide : 0 < 2)).trans exact_optima.2⟩

theorem maximum (h : 2 ≤ n) : IsGreatest (ratios n) (M n) := by
  rw [ratios_eq,M_eq]; exact order_maximum h

theorem fixed (h : 66 ≤ n) :
    (n:ℝ)^(4/3:ℝ)/12 - n < M n ∧ M n ≤ (n:ℝ)^(4/3:ℝ)/12 + 2*n := by
  rw [M_eq]; exact order_limits h

theorem fixed_limit :
    Tendsto (fun n : ℕ => M n/(n:ℝ)^(4/3:ℝ)) atTop (𝓝 (1/12:ℝ)) ∧
    (fun n : ℕ => M n - (n:ℝ)^(4/3:ℝ)/12) =O[atTop] fun n => (n:ℝ) := by
  refine ⟨order_limit.congr (by intro x; rw [M_eq]),IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventually_ge_atTop 66] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(fixed hn).1,(fixed hn).2,Nat.cast_nonneg (α := ℝ) n]

open Bands.Specimen in
theorem stability {z : ℕ → Bands.Specimen} (o : Tendsto (fun i => (z i).N) atTop atTop)
    (h : Tendsto (fun i => ((z i).D:ℝ)/resistance (z i).G (z i).a (z i).b /
      ((z i).N:ℝ)^(4/3:ℝ)) atTop (𝓝 (1/12))) :
    (∀ᶠ i in atTop, 4 < (z i).D) ∧
    Tendsto (fun i => (z i).X) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (z i).Y) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => ((z i).D:ℝ)/((z i).N:ℝ)^(1/3:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun i => (z i).C/(z i).N) atTop (𝓝 (1/12)) := by
  have r : Tendsto (fun i => (z i).rate) atTop (𝓝 (1/12)) := by
    simpa only [rate,C,resistance,div_inv_eq_mul] using h
  obtain ⟨x,y,d⟩ := order_stability o r
  refine ⟨?_,x,y,d,capacity_limit o r⟩
  have p := r.sub ((small_remainder.comp o).const_mul 2)
  rw [mul_zero,sub_zero] at p
  filter_upwards [p.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/12))] with i hi
  have e : 0 < (z i).core := by
    refine lt_of_lt_of_le hi ?_
    simp only [Function.comp_apply,rate,core,← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(z i).C_le]) (by positivity)
  by_contra! le
  have u : ((z i).D:ℝ) ≤ 4 := by exact_mod_cast le
  exact e.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (z i).C_pos.le) (by positivity))

def P (s : ℕ) := if s = 1 then (2:ℝ) else F (s+1)

theorem partition (L : List ℕ) (h : 0 < k) (budget : L.sum ≤ k)
    (parts : ∀ s ∈ L, 0 < s ∧ s+s ≤ k) : (L.map P).sum ≤ F (k+1) := by
  have e : L.map P = L.map Parallel.value := List.map_congr_left fun s hs => by
    simp only [P,Parallel.value,F_eq (parts s hs).1]
  rw [e,F_eq h]; exact Parallel.partition L h budget parts

theorem parallel :
    (∀ k : ℕ, 2 ≤ k → 2*(k:ℝ) ≤ F (k+1)) ∧
    (∀ k : ℕ, 4 ≤ k → 5*((k/2:ℕ):ℝ)+2*((k%2:ℕ):ℝ) ≤ F (k+1)) ∧
    ∀ s m j : ℕ, 0 < s → 2 ≤ m → (m:ℝ)*F (s+1)+2*j ≤ F (m*s+j+1) := by
  refine ⟨fun k hk => ?_,fun k hk => ?_,fun s m j hs hm => ?_⟩
  · rw [F_eq (by omega)]; exact Parallel.path_bound hk
  · rw [F_eq (by omega)]; exact Parallel.mixed_bound hk
  · have p : 0 < m*s+j := Nat.add_pos_left (Nat.mul_pos (by omega) hs) _
    rw [F_eq p,F_eq hs]; exact Parallel.replicate_bound hs hm j

theorem cover {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    (sc : SimpleConnected G) (n : 1 < Fintype.card V) (h : 0 < k)
    (ex : Excludes G (k+1)) (z : V) :
    let N := (Fintype.card V:ℝ)
    let L := Real.log N
    let d := Real.log ((maxDeg G:ℝ)+2)
    Summable (Law.tailProb G z) ∧
      (N-1)*L*(L-4*Real.log (1+L)-8)/(8*F (k+1)*d) ≤ Law.expected G z ∧
      (96 ≤ L → N*L^2/(32*F (k+1)*d) ≤ (N-1)*L*(L-4*Real.log (1+L)-8)/(8*F (k+1)*d)) := by
  rw [F_eq h]
  exact cover_bound sc n h ex z

end Cover.RM
end
