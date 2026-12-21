module
public import PlanarCover.Tails
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Rat.BigOperators
/-! The finite word law of the random walk. Time zero is observed. The
expectation of a nonnegative integer-valued time is the sum of its tail
probabilities, and finiteness is an explicit part of every claim below. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] (G : V → Finset V)

def probability : (t : ℕ) → V → (Fin t → V) → ℚ
  | 0, _, _ => 1
  | t+1, x, w => if w 0 ∈ G x then probability t (w 0) (Fin.tail w) / (G x).card else 0

def misses {t : ℕ} (S : Finset V) (x : V) (w : Fin t → V) : Prop :=
  ∃ v ∈ S, v ≠ x ∧ ∀ i, v ≠ w i

instance {t : ℕ} (S : Finset V) (x : V) (w : Fin t → V) : Decidable (misses S x w) := by
  unfold misses; infer_instance

omit [Fintype V] in
lemma nonneg (t : ℕ) (x : V) (w : Fin t → V) : 0 ≤ probability G t x w := by
  induction t generalizing x with
  | zero => simp [probability]
  | succ t ih =>
    rw [probability]
    split
    · exact div_nonneg (ih _ _) (Nat.cast_nonneg _)
    · exact le_rfl

lemma split (t : ℕ) (x : V) (f : (Fin (t+1) → V) → ℚ) :
    ∑ w, probability G (t+1) x w * f w =
    avg G x (fun y => ∑ w : Fin t → V, probability G t y w * f (Fin.cons y w)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => V)),Fintype.sum_prod_type]
  unfold avg
  have eq (y : V) :
      (∑ w : Fin t → V, probability G (t+1) x (Fin.cons y w) * f (Fin.cons y w)) =
      if y ∈ G x then (∑ w, probability G t y w * f (Fin.cons y w)) / (G x).card else 0 := by
    by_cases h : y ∈ G x
    · simp only [probability,Fin.cons_zero,h,if_true,Fin.tail_cons,div_eq_mul_inv]
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    · simp [probability,h]
  change (∑ y, ∑ w : Fin t → V, probability G (t+1) x (Fin.cons y w) * f (Fin.cons y w)) = _
  simp only [eq]
  rw [← sum_filter]
  simp [div_eq_mul_inv,sum_mul]

lemma normalized (pos : ∀ x, (G x).Nonempty) (t : ℕ) (x : V) :
    ∑ w, probability G t x w = 1 := by
  induction t generalizing x with
  | zero => simp [probability]
  | succ t ih =>
    have h := split G t x (fun _ => 1)
    simp only [mul_one,ih] at h
    have p : ((G x).card:ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr (pos x)).ne'
    simpa [avg,p] using h

omit [Fintype V] in
lemma tail_cons {t : ℕ} (S : Finset V) (x y : V) (w : Fin t → V) :
    misses S x (Fin.cons y w) ↔ misses (S.erase x) y w := by
  simp only [misses,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,mem_erase]
  exact exists_congr fun _ => by tauto

def survival (S : Finset V) (x : V) (t : ℕ) : ℚ :=
  ∑ w : Fin t → V, probability G t x w * (if misses S x w then 1 else 0)

lemma survival_eq (S : Finset V) (x : V) (t : ℕ) : survival G S x t = late G t S x := by
  induction t generalizing x S with
  | zero =>
    have e (w : Fin 0 → V) : misses S x w ↔ (S.erase x).Nonempty := by
      simp [misses,Finset.Nonempty,mem_erase,and_comm]
    simp [survival,e,probability,late]
  | succ t ih =>
    unfold survival
    rw [split,late]
    have e (y : V) :
        (∑ w : Fin t → V, probability G t y w * (if misses S x (Fin.cons y w) then 1 else 0)) =
          late G t (S.erase x) y := by
      simp only [tail_cons]
      exact ih _ _
    simp only [e]

lemma survival_nonneg (S : Finset V) (x : V) (t : ℕ) : 0 ≤ survival G S x t :=
  sum_nonneg fun w _ => mul_nonneg (nonneg _ _ _ _) (by split <;> norm_num)

omit [Fintype V] in
lemma empty_late (t : ℕ) (x : V) : late G t ∅ x = 0 := by
  induction t generalizing x with
  | zero => simp [late]
  | succ t ih => simp [late,avg,ih]

omit [Fintype V] in
lemma increment (t : ℕ) (S : Finset V) (x : V) :
    cost G (t+1) S x = cost G t S x + late G t S x := by
  induction t generalizing S x with
  | zero => simp [cost,late,avg]
  | succ t ih =>
    rw [cost,cost,late]
    split
    · simp only [avg,ih,sum_add_distrib,add_div,add_assoc]
    · rename_i he
      have e : S.erase x = ∅ := not_nonempty_iff_eq_empty.mp he
      simp [e,avg,empty_late]

theorem finite (S : Finset V) (x : V) (t : ℕ) :
    ∑ k ∈ range t, (survival G S x k : ℝ) = (cost G t S x:ℝ) := by
  induction t with
  | zero => simp [cost]
  | succ t ih => rw [sum_range_succ,ih,increment,survival_eq,Rat.cast_add]


def tailProb (x : V) (k : ℕ) : ℝ := survival G univ x k

/-- The expectation, defined by its convergent real tail sum. Users of
this definition also supply the summability assertion. -/
def expected (x : V) : ℝ := ∑' k, tailProb G x k

theorem expectation (x : V) {C : ℝ} (h : ∀ t, (cost G t univ x : ℝ) ≤ C) :
    Summable (tailProb G x) ∧ expected G x ≤ C := by
  have nn (k) : 0 ≤ tailProb G x k := by
    unfold tailProb; exact_mod_cast survival_nonneg G univ x k
  have le (t : ℕ) : ∑ k ∈ range t, tailProb G x k ≤ C :=
    (finite G univ x t).trans_le (h t)
  exact ⟨summable_of_sum_range_le nn le, Real.tsum_le_of_sum_range_le nn le⟩

end Cover.Law
end
