import Enumeration.Specified
import Ferrers

/-!
# Pairwise minima and the global multiplier

We take a genuine minimum separately on each color. The values depend
only on the law and do not depend on a choice of minimizing labels.
-/

open Matrix Finset
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration

variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, Nontrivial (V i)]
  (w : Law V)

theorem distinct_nonempty (i : I) :
    (univ.filter fun z : V i × V i => z.1 ≠ z.2).Nonempty := by
  obtain ⟨a,b,h⟩ := exists_pair_ne (V i)
  exact ⟨(a,b), by simp [h]⟩

def gamma (i : I) : ℝ :=
  (univ.filter fun z : V i × V i => z.1 ≠ z.2).inf' (distinct_nonempty (V := V) i)
    (fun z => w.odds i z.1 z.2)

theorem gamma_attained (i : I) :
    ∃ a b, a ≠ b ∧ gamma w i = w.odds i a b := by
  obtain ⟨z,hz,h⟩ := exists_mem_eq_inf' (distinct_nonempty (V := V) i)
    (fun z => w.odds i z.1 z.2)
  exact ⟨z.1,z.2,(mem_filter.mp hz).2,h⟩

theorem gamma_le (i : I) {a b : V i} (h : a ≠ b) : gamma w i ≤ w.odds i a b :=
  inf'_le (s := univ.filter fun z : V i × V i => z.1 ≠ z.2) (b := (a,b))
    (fun z => w.odds i z.1 z.2) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem minimizing_iff (i : I) {a b : V i} (h : a ≠ b) :
    w.odds i a b = gamma w i ↔
      ∀ c d : V i, c ≠ d → w.odds i a b ≤ w.odds i c d := by
  refine ⟨fun e c d ne => e.trans_le (gamma_le w i ne), fun l => ?_⟩
  obtain ⟨c,d,ne,e⟩ := gamma_attained w i
  exact le_antisymm ((l c d ne).trans_eq e.symm) (gamma_le w i h)

theorem gamma_rates : Rates w (gamma w) := by
  intro i
  obtain ⟨a,b,ne,h⟩ := gamma_attained w i
  exact ⟨h.symm ▸ (w.bounds i ne).1, h.symm ▸ (w.bounds i ne).2, fun _ _ => gamma_le w i⟩

theorem uniform_odds (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    (i : I) (a b : V i) :
    (normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)).odds i a b =
      1 / ((Fintype.card (V i) : ℝ) - 1)^2 := by
  have n : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Law.odds, normal, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have e : 1 - 1 / (Fintype.card (V i) : ℝ) =
      ((Fintype.card (V i) : ℝ) - 1) / Fintype.card (V i) := by
    rw [sub_div, div_self n.ne']
  rw [e, div_mul_div_comm, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero n.ne' n.ne'), one_mul, sq]

theorem uniform_gamma (V : I → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] (i : I) :
    gamma (normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)) i =
      1 / ((Fintype.card (V i) : ℝ) - 1)^2 := by
  obtain ⟨a,b,_,h⟩ := gamma_attained (normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)) i
  exact h.trans (uniform_odds V i a b)

theorem binary_gamma (V : I → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] (i : I) (hi : Fintype.card (V i) = 2) :
    gamma (normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)) i = 1 := by
  rw [uniform_gamma V i, hi]
  norm_num

variable [Fintype I] [DecidableEq I] (o : Point V) (P : Rel V)

theorem global_multiplier (h : 2 ≤ (univ.filter P).card) :
    minor w o univ P ≤ (1 - ∏ i, gamma w i) * ∏ z ∈ univ.filter P, w.gram univ id z z := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
  have he := specified_pair w o P x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne
  rw [← price_filter] at he
  refine he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _)
    (prod_nonneg fun _ _ => (w.gram_psd univ id).diag_nonneg))
  apply prod_le_prod (fun i _ => (gamma_rates w i).1.le)
  intro i _
  by_cases hi : x i = y i
  · rw [Law.corr, if_pos hi]
    exact (gamma_rates w i).2.1
  rw [Law.corr, if_neg hi]
  exact gamma_le w i hi

/-- The strict-ratio upper bound with the actual minima, for every subunit law. -/
theorem gamma_gap (hp : 0 < Hbox w o univ P)
    (hl : minor w o univ P / Hbox w o univ P < 1) :
    minor w o univ P / Hbox w o univ P ≤ 1 - ∏ i, gamma w i := by
  have sup : Supported univ P := fun x y he => by
    rw [show x = y from funext fun i => he i (mem_univ _)]
  obtain h|h := from_slices _ _ _ (all_slices w o _ (gamma_rates w))
    (fun i => (gamma_rates w i).1) _ _ sup hp
  · exact (((div_lt_one hp).mp hl).ne h.2).elim
  exact h.2

end Ferrers.Enumeration
