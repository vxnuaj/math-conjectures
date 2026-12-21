module
public import PlanarCover.Poisson
public import PlanarCover.WalkLaw
import Mathlib.Data.Rat.BigOperators
/-! Finiteness of all cover expectations and the first-step equation.
The same random-walk laws are used for upper and lower estimates. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Filter
open scoped Topology
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

omit [DecidableEq V] in
lemma degree_pos (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V) :
    0 < ((G x).card : ℝ) := by exact_mod_cast card_pos.mpr (neighbors sc n x)

omit [DecidableEq V] in
lemma vol_pos (sc : SimpleConnected G) (n : 1 < Fintype.card V) : 0 < vol G :=
  sum_pos (fun x _ => degree_pos sc n x) (card_pos.mp (by rw [card_univ]; omega))

omit [Fintype V] in
lemma step_cost (S : Finset V) (x : V) (h : (S.erase x).Nonempty) (t : ℕ) :
    (cost G (t+1) S x : ℝ) =
      1 + (∑ y ∈ G x, (cost G t (S.erase x) y : ℝ)) / (G x).card := by
  simp [cost,h,avg]

lemma cost_le (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    (S : Finset V) (x : V) (t : ℕ) :
    (cost G t S x : ℝ) ≤ ∑ v ∈ S, H G v x := by
  have pos (S : Finset V) (x : V) : 0 ≤ ∑ v ∈ S, H G v x :=
    sum_nonneg fun v _ => H_nn sc v x
  induction t generalizing S x with
  | zero => simpa [cost] using pos S x
  | succ t ih =>
    by_cases h : (S.erase x).Nonempty
    · rw [step_cost _ x h]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun v => H G v x)
        (erase_subset x S) (fun v _ _ => H_nn sc v x))
      rw [← le_sub_iff_add_le', div_le_iff₀ (degree_pos sc n x)]
      apply (sum_le_sum fun y (_ : y ∈ G x) => ih (S.erase x) y).trans
      rw [sum_comm]
      have eq (v) (hv : v ∈ S.erase x) :
          ∑ y ∈ G x, H G v y = ((G x).card : ℝ) * H G v x - (G x).card := by
        have e := off sc (mem_erase.mp hv).1.symm
        rw [lap] at e
        linarith
      rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      have u : (1:ℝ) ≤ (S.erase x).card := by exact_mod_cast card_pos.mpr h
      linarith only [mul_le_mul_of_nonneg_right u (degree_pos sc n x).le]
    · simpa [cost,h] using pos S x

def target (G : V → Finset V) (S : Finset V) (x : V) :=
  ∑' t, (survival G S x t : ℝ)

lemma sums (sc : SimpleConnected G) (n : 1 < Fintype.card V) (S : Finset V) (x : V) :
    Summable fun t => (survival G S x t : ℝ) := by
  have nn (t) : 0 ≤ (survival G S x t : ℝ) := by exact_mod_cast survival_nonneg G S x t
  exact summable_of_sum_range_le nn (fun t => (finite G S x t).trans_le (cost_le sc n S x t))

lemma convergence (sc : SimpleConnected G) (n : 1 < Fintype.card V) (S : Finset V) (x : V) :
    Tendsto (fun t => (cost G t S x : ℝ)) atTop (𝓝 (target G S x)) := by
  simpa only [target,finite] using (sums sc n S x).hasSum.tendsto_sum_nat

lemma target_mono (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {S T : Finset V} (st : S ⊆ T) (x : V) : target G S x ≤ target G T x := by
  refine (sums sc n S x).tsum_le_tsum ?_ (sums sc n T x)
  intro t
  rw [Rat.cast_le]
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (nonneg _ _ _ _)
  have u : misses S x w → misses T x w := by
    rintro ⟨v,hv,h⟩
    exact ⟨v,st hv,h⟩
  split_ifs <;> norm_num
  exact absurd (u (by assumption)) (by assumption)

lemma bellman (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {S : Finset V} {x : V} (h : (S.erase x).Nonempty) :
    target G S x = 1 + (∑ y ∈ G x, target G (S.erase x) y) / (G x).card := by
  have h₁ := (convergence sc n S x).comp (tendsto_add_atTop_nat 1)
  have h₂ := tendsto_finsetSum (G x) (fun y _ => convergence sc n (S.erase x) y)
  have h₃ := tendsto_const_nhds (x := (1:ℝ)) |>.add (h₂.div_const ((G x).card : ℝ))
  apply tendsto_nhds_unique h₁
  simpa only [Function.comp_def,step_cost S x h] using h₃

lemma target_off (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {S : Finset V} {x : V} (h : S.Nonempty) (u : x ∉ S) :
    lap G (target G S) x = (G x).card := by
  have h' := bellman sc n (S := S) (x := x) (by simpa [erase_eq_of_notMem u])
  rw [erase_eq_of_notMem u] at h'
  rw [lap,h']
  field_simp [(degree_pos sc n x).ne']
  ring

lemma target_erase (S : Finset V) (x : V) :
    target G S x = target G (S.erase x) x := by
  have eq (t) : survival G S x t = survival G (S.erase x) x t := by
    rw [survival_eq,survival_eq]
    cases t <;> simp [late]
  simp only [target,eq]

lemma single_zero (G : V → Finset V) (x : V) : target G {x} x = 0 := by
  rw [target_erase]
  simp [target,survival_eq,empty_late]

/-- The Poisson solution coincides with the expected hitting time. -/
theorem single (sc : SimpleConnected G) (n : 1 < Fintype.card V) (v x : V) :
    target G {v} x = H G v x := by
  apply le_antisymm
  · have h := le_of_tendsto (convergence sc n {v} x) (Eventually.of_forall
      (fun t => cost_le sc n {v} x t))
    simpa using h
  apply sub_nonneg.mp
  change 0 ≤ (target G {v} - H G v) x
  apply min_lap sc (v := v) (by simp [H_zero sc,single_zero])
  intro z l
  have nv : z ≠ v := by rintro rfl; simp [H_zero sc,single_zero] at l
  rw [lap_sub,off sc nv,target_off sc n (singleton_nonempty _) (by simpa),sub_self]

lemma H_le (sc : SimpleConnected G) (n : 1 < Fintype.card V) (v x : V) :
    H G v x ≤ expected G x := by
  rw [← single sc n v x]
  exact target_mono sc n (subset_univ _) _

end Cover.Law
