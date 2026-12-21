module
public import PlanarCover.ResistancePlant
public import PlanarCover.ResistanceLayers
public import PlanarCover.BoostWitness
import Mathlib.Tactic.FieldSimp
/-! Both inequalities in the resistance calculation for the graph
with decorated end joins. The attaining test is a weighted staircase. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Finset Strip
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {r : V → ℕ} {j t : ℕ} {a b : V} {C : ℚ} {w : ℕ → ℕ}

def stair (r : V → ℕ) (w : ℕ → ℕ) (C : ℚ) (j : ℕ) (x : V) : ℚ :=
  ∑ i ∈ range (r x), step w i / weight C j i

omit [DecidableEq V] in
lemma stair_exact (hi : ∀ x, r x ≤ j+1) (cp : 0 < C) (p : 0 < j)
    (sz : ∀ i, i ≤ j+1 → (part r i).card = w i) (pos : ∀ i, i ≤ j+1 → 0 < w i) :
    let f := stair r w C j
    E (joins r) f + 2*(C-1)*(cross r f 0+cross r f j) =
      2 * ∑ i ∈ range (j+1), step w i / weight C j i := by
  intro f
  rw [energy _ _ _ hi, mul_assoc 2,← mul_add,← weighted_cross _ f C p]
  congr 1
  refine sum_congr rfl fun i h => ?_
  have q := mem_range.mp h
  have eq (x) (hx : x ∈ part r i) (y) (hy : y ∈ part r (i+1)) :
      (f x-f y)^2 = (step w i / weight C j i)^2 := by
    unfold f stair
    rw [(member r _ _).mp hx,(member r _ _).mp hy,sum_range_succ]
    ring
  unfold cross
  rw [sum_congr rfl (fun x hx => sum_congr rfl (eq x hx))]
  simp only [sum_const,nsmul_eq_mul,sz i q.le,sz (i+1) q,step]
  have u : (0:ℚ) < w i := by exact_mod_cast pos i q.le
  have v : (0:ℚ) < w (i+1) := by exact_mod_cast pos (i+1) q
  have l : 0 < weight C j i := by unfold weight; split <;> positivity
  field_simp

theorem reduced_series {H : W → Finset W} {ι : V → W}
    (hi : ∀ x, r x ≤ j+1) (p : 1 < j)
    (sz : ∀ i, i ≤ j+1 → (part r i).card = w i) (pos : ∀ i, i ≤ j+1 → 0 < w i)
    (ha : part r 0 = {a}) (hb : part r (j+1) = {b}) (sc : SimpleConnected H)
    (red : Reduction (joins r) H ι (shoulders r j) (pole r a b) t) :
    distance H (ι b) (ι a) = j+1 ∧
    resistance H (ι b) (ι a) =
      ((∑ i ∈ range (j+1), step w i / weight (c t) j i : ℚ) : ℝ) := by
  have lo (i) (l : i ≤ j+1) : (part r i).Nonempty := by
    rw [← card_pos,sz i l]; exact pos i l
  have ra : r a = 0 := (member ..).mp (by rw [ha];simp)
  have rb : r b = j+1 := (member ..).mp (by rw [hb];simp)
  have ne : ι b ≠ ι a := fun e => by have := red.inj e; subst b; omega
  refine ⟨(red.metric _ _).trans (join_values (by omega) lo hi hb ha).1,?_⟩
  let s := ∑ i ∈ range (j+1), step w i / weight (c t) j i
  have ps : 0 < s := by
    apply sum_pos _ (nonempty_range_iff.mpr (by omega))
    intro i e
    have h := mem_range.mp e
    have u : (0:ℚ) < w i := by exact_mod_cast pos i h.le
    have v : (0:ℚ) < w (i+1) := by exact_mod_cast pos (i+1) h
    have l : 0 < weight (c t) j i := by
      unfold weight; split
      · exact c_pos t
      · norm_num
    unfold step
    positivity
  have pr : (0:ℝ) < s := by exact_mod_cast ps
  have cp := capacity_pos sc ne
  have cost := (end_edges p ha hb).2
  apply le_antisymm
  · have z := lower_capacity ne (G := H) (K := 2/s) (by
      intro g ga gb
      have e := priced_series hi (c_pos t) (by omega) sz pos ha hb (g ∘ ι) (-(1/s))
      rw [Function.comp_apply,Function.comp_apply,ga,gb] at e
      have u := red.lower g
      rw [extraCost,cost] at u
      have eq : 2 * (-(1/s))^2 * s = 2/s := by field_simp
      change 4 * -(1/s) * (0-1) ≤ _ + 2 * (-(1/s))^2 * s at e
      rw [eq] at e
      simp only [div_eq_mul_inv] at e ⊢
      linarith only [e,u])
    rw [Rat.cast_div,Rat.cast_ofNat] at z
    rw [resistance,← one_div,div_le_iff₀ cp]
    linarith only [(div_le_iff₀ pr).mp z]
  let f := stair r w (c t) j
  obtain ⟨g,tg,en⟩ := red.lift f
  have g1 : g (ι b) = s := by change (g ∘ ι) b = s; rw [tg]; unfold f stair; rw [rb]
  have g0 : g (ι a) = 0 := by change (g ∘ ι) a = 0; rw [tg]; simp [f,stair,ra]
  rw [extraCost,cost] at en
  have exactE : E H g = 2*s := en.trans (stair_exact hi (c_pos t) (by omega) sz pos)
  have upper := cap_le (G := H) (a := ι b) (b := ι a) (f := fun x => g x / s)
    (by rw [g1,div_self ps.ne']) (by rw [g0,zero_div])
  rw [scale,exactE,show 2*s/s^2 = 2/s by field_simp,Rat.cast_div,Rat.cast_ofNat] at upper
  rw [resistance,← one_div,le_div_iff₀ cp]
  linarith only [(le_div_iff₀ pr).mp upper]

end Cover.Voltage.Bands
end
