module
public import PlanarCover.OrderStability
public import PlanarCover.ResistanceFacts
import Mathlib.Tactic.FieldSimp
/-! The complete joins used to obtain the fixed-order obstruction.
We give both sides of the series formula and the exact distance.
The stability conclusions concern the original graphs. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Finset Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {r : V → ℕ} {d : ℕ} {a b : V}

theorem join_values (dp : 0 < d) (lo : ∀ i, i ≤ d → (part r i).Nonempty)
    (hi : ∀ x, r x ≤ d) (ha : part r d = {a}) (hb : part r 0 = {b}) :
    distance (joins r) a b = d ∧
    resistance (joins r) a b = ((∑ i ∈ range d, step (profile r) i : ℚ) : ℝ) := by
  have sc := simple r lo hi b hb
  have ra := (member r d a).mp (by rw [ha]; simp)
  have rb := (member r 0 b).mp (by rw [hb]; simp)
  have ne : a ≠ b := by intro e; rw [e,rb] at ra; omega
  have lip (x y) (e : y ∈ joins r x) : r y ≤ r x+1 := by rw [linked] at e; omega
  constructor
  · have far := level_bound r a b _ (distance_mem sc a b)
    rw [ra,rb,zero_add] at far
    have walk (i : ℕ) (t : i ≤ d) (x) (l : r x = i) : x ∈ ball (joins r) b i := by
      induction i generalizing x with
      | zero =>
        have j := (member r 0 x).mpr l
        rw [hb] at j
        rw [mem_singleton.mp j]
        exact center _ _ _
      | succ i ih =>
        obtain ⟨y,j⟩ := lo i (by omega)
        rw [member] at j
        exact absorb _ i (ih (by omega) y j) ((linked ..).mpr (.inl (by omega)))
    exact le_antisymm (le_of_not_gt fun h => (far_iff sc).mpr h (walk d le_rfl a ra)) far
  refine le_antisymm ?_ (layer_resistance sc ne ha hb hi lip)
  have pos (i) (l : i ≤ d) : 0 < profile r i := card_pos.mpr (lo i l)
  let s := ∑ i ∈ range d, step (profile r) i
  have ps : 0 < s := by
    apply sum_pos _ (nonempty_range_iff.mpr dp.ne')
    intro i h
    have h' := mem_range.mp h
    unfold step
    exact one_div_pos.mpr (mul_pos (by exact_mod_cast pos i h'.le)
      (by exact_mod_cast pos (i+1) h'))
  have cap := lower_capacity (G := joins r) ne (K := 2/s) (by
    intro f ea eb
    have e := series r hi (fun _ _ => rfl) pos hb ha f (-(1/s))
    rw [ea,eb] at e
    change 4 * -(1/s) * (0-1) ≤ E (joins r) f + 2 * (-(1/s))^2 * s at e
    have t : 2 * (-(1/s))^2 * s = 2/s := by field_simp
    rw [t] at e
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e])
  have p : (0:ℝ) < s := by exact_mod_cast ps
  rw [Rat.cast_div,Rat.cast_ofNat] at cap
  rw [resistance,← one_div,div_le_iff₀ (capacity_pos sc ne)]
  linarith only [(div_le_iff₀ p).mp cap]

namespace Specimen
variable {z : ℕ → Specimen}

theorem capacity_limit (o : Tendsto (fun i => (z i).N) atTop atTop)
    (h : Tendsto (fun i => (z i).rate) atTop (𝓝 (1/12))) :
    Tendsto (fun i => (z i).C/(z i).N) atTop (𝓝 (1/12)) := by
  have v := h.div (order_stability o h).2.2 one_ne_zero
  rw [div_one] at v
  refine v.congr fun i => ?_
  have np := (z i).N_pos
  have dp : (0:ℝ) < (z i).D := by exact_mod_cast distance_pos (z i).sc (z i).ne
  change (z i).rate / ((z i).D / ((z i).N:ℝ)^(1/3:ℝ)) = _
  rw [rate,show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add np,Real.rpow_one]
  field_simp

end Specimen
end Cover.Voltage.Bands
end
