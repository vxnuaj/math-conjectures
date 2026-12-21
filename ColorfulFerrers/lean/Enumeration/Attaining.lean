import Enumeration.Gamma

/-!
# Every minimizing pair attains the sharp gap
-/

open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration
variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- An arbitrary ordered pair differing on every axis. Each line has
at most one omitted point, so the exact diagonal multiplier is the ratio. -/
theorem pair_exact (w : Law V) (o : Point V) (y : Fin 2 → Point V)
    (diff : ∀ i, y 0 i ≠ y 1 i) :
    let P := fun z => z ∈ Set.range y
    Law.Code y ∧ Hbox w o univ P = w.diagProd univ y ∧ 0 < Hbox w o univ P ∧
      minor w o univ P / Hbox w o univ P =
        1 - ∏ i, w.odds i (y 0 i) (y 1 i) := by
  have code : Law.Code y := by
    intro i
    obtain ⟨j,hj⟩ := exists_ne i
    have ne : Law.line i (y 0) ≠ Law.line i (y 1) := fun h => diff j (congrFun h ⟨j,hj⟩)
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  have inj : Injective y := fun _ _ h => code (Classical.arbitrary I) (by dsimp; rw [h])
  have e := (code_lines w o y code).trans (Law.H_code w code)
  have pos : 0 < w.diagProd univ y := by
    refine prod_pos fun j _ => prod_pos fun i _ => ?_
    have le := w.pair_sum i (diff i)
    have h0 := w.pos i (y 0 i)
    have h1 := w.pos i (y 1 i)
    fin_cases j
    · change 0 < 1 - w.p i (y 0 i)
      linarith
    · change 0 < 1 - w.p i (y 1 i)
      linarith
  refine ⟨code,e,pos.trans_eq e.symm,?_⟩
  rw [code_minor w o y inj, w.two, e, mul_div_cancel_right₀ _ pos.ne']
  simp only [Law.corr, if_neg (diff _)]

variable [∀ i, Nontrivial (V i)]

theorem attaining_pair (w : Law V) (o : Point V) (y : Fin 2 → Point V)
    (diff : ∀ i, y 0 i ≠ y 1 i)
    (hmin : ∀ i, w.odds i (y 0 i) (y 1 i) = gamma w i) :
    let P := fun z => z ∈ Set.range y
    Law.Code y ∧ 0 < Hbox w o univ P ∧
      minor w o univ P / Hbox w o univ P = 1 - ∏ i, gamma w i ∧
      1 - ∏ i, gamma w i < 1 := by
  obtain ⟨code,_,hp,e⟩ := pair_exact w o y diff
  simp only [hmin] at e
  exact ⟨code,hp,e,sub_lt_self _ (prod_pos fun i _ => (gamma_rates w i).1)⟩

theorem attaining_mass (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
    (o : Point V) (y : Fin 2 → Point V) (diff : ∀ i, y 0 i ≠ y 1 i)
    (hmin : ∀ i, (normal w hw).odds i (y 0 i) (y 1 i) = gamma (normal w hw) i) :
    let q := normal w hw
    let P := fun z => z ∈ Set.range y
    Law.Code y ∧ 0 < density q o univ P ∧
      ratio w P / density q o univ P = 1 - ∏ i, gamma q i ∧
      1 - ∏ i, gamma q i < 1 := by
  have h := attaining_pair (normal w hw) o y diff hmin
  dsimp only at h ⊢
  rw [Hbox_eq w hw o, ← bridge w hw o] at h
  exact h

/-- The maximum over strict ratios for subunit laws, including the value zero. -/
theorem greatest_strict (w : Law V) (o : Point V) :
    let R := fun P => minor w o univ P / Hbox w o univ P
    IsGreatest {r : ℝ | ∃ P, 0 < Hbox w o univ P ∧ R P < 1 ∧ R P = r}
      (1 - ∏ i, gamma w i) := by
  choose a b he using gamma_attained w
  let y : Fin 2 → Point V := ![a,b]
  obtain ⟨_,hp,e,h⟩ := attaining_pair w o y (fun i => (he i).1) (fun i => (he i).2.symm)
  refine ⟨⟨_, hp, e.trans_lt h, e⟩, ?_⟩
  rintro _ ⟨P,pos,lt,rfl⟩
  exact gamma_gap w o P pos lt

/-- Exact zero as the greatest strict ratio when every alphabet is binary. -/
theorem binary_maximum (o : Point V) (h : ∀ i, Fintype.card (V i) = 2) :
    let w := normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)
    let R := fun P => minor w o univ P / Hbox w o univ P
    IsGreatest {r : ℝ | ∃ P, 0 < Hbox w o univ P ∧ R P < 1 ∧ R P = r} 0 := by
  have eq (i : I) := binary_gamma V i (h i)
  simpa only [eq, prod_const_one, sub_self] using
    greatest_strict (normal (V := V) (fun _ _ => 1) (fun _ _ => one_pos)) o

end Ferrers.Enumeration
