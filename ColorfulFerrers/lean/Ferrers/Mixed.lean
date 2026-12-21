import Ferrers.Grid
import Ferrers.Recursion
import Ferrers.Gap

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]
def Mixed (A B : Rel V) (j : I) (x : Point V) := ∃ c d : V j,
  A (update x j c) ∧ ¬B (update x j c) ∧ B (update x j d) ∧ ¬A (update x j d)

variable (w : Law V) (A B : Rel V) (j : I) (x : Point V)

omit [∀ i, DecidableEq (V i)] in
theorem lm_nn : 0 ≤ lineMass w A j x := by
  refine sub_nonneg.mpr ((sum_le_sum ?_).trans (w.total j))
  intro c _
  split <;> [exact le_rfl;exact (w.pos j c).le]

def diffSum : ℝ := ∑ c, if A (update x j c) ∧ ¬ B (update x j c) then w.p j c else 0

omit [∀ i, DecidableEq (V i)] in
theorem diff_nn : 0 ≤ diffSum w A B j x := by
  exact sum_nonneg fun c _ => by split <;> [exact (w.pos j c).le;exact le_rfl]

omit [∀ i, DecidableEq (V i)] in
theorem line_saving :
    lineMass w (fun y => A y ∨ B y) j x * lineMass w (fun y => A y ∧ B y) j x =
    lineMass w A j x * lineMass w B j x - diffSum w A B j x * diffSum w B A j x := by
  have aux (a b c : ℝ) : a-b+c = a-(b-c) := by ring
  let U := fun y => A y ∨ B y
  let T := fun y => A y ∧ B y
  have h1 : lineMass w A j x = lineMass w U j x + diffSum w B A j x := by
    unfold lineMass diffSum U
    rw [aux,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro c _
    by_cases a : A (update x j c) <;> by_cases b : B (update x j c) <;> simp [a,b]
  have h2 : lineMass w B j x = lineMass w U j x + diffSum w A B j x := by
    unfold lineMass diffSum U
    rw [aux,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro c _
    by_cases a : A (update x j c) <;> by_cases b : B (update x j c) <;> simp [a,b]
  have h3 : lineMass w T j x = lineMass w A j x + diffSum w A B j x := by
    unfold lineMass diffSum T
    rw [aux,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro c _
    by_cases a : A (update x j c) <;> by_cases b : B (update x j c) <;> simp [a,b]
  change lineMass w U j x * lineMass w T j x = _
  rw [h3,h1,h2]
  ring

omit [∀ i, DecidableEq (V i)] in
theorem line_same (no : ¬Mixed A B j x) :
    lineMass w (fun y => A y ∨ B y) j x * lineMass w (fun y => A y ∧ B y) j x =
    lineMass w A j x * lineMass w B j x := by
  rw [line_saving]
  by_cases e : ∃ c, A (update x j c) ∧ ¬ B (update x j c)
  · obtain ⟨c,u,v⟩ := e
    have z : diffSum w B A j x = 0 := sum_eq_zero fun d _ =>
      if_neg fun h => no ⟨c,d,u,v,h.1,h.2⟩
    rw [z,mul_zero,sub_zero]
  have z : diffSum w A B j x = 0 := sum_eq_zero fun c _ => if_neg fun h => e ⟨c,h⟩
  rw [z,zero_mul,sub_zero]

def Opposite (w : Law V) (A B : Rel V) (j : I) (x : Point V) (g : ℝ) := ∃ c d : V j,
  A (update x j c) ∧ ¬B (update x j c) ∧ B (update x j d) ∧ ¬A (update x j d) ∧
  g ≤ w.odds j c d

omit [∀ i, DecidableEq (V i)] in
theorem line_loss (g : ℝ) (hg : 0 ≤ g) (bad : Opposite w A B j x g) :
    lineMass w (fun y => A y ∨ B y) j x * lineMass w (fun y => A y ∧ B y) j x ≤
    (1-g) * (lineMass w A j x * lineMass w B j x) := by
  obtain ⟨c,d,u,v,r,t,low⟩ := bad
  have ne : c ≠ d := fun h => t (h ▸ u)
  have aux (P Q : Rel V) (a : V j) (l : P (update x j a)) (m : ¬Q (update x j a)) :
      w.p j a ≤ diffSum w P Q j x ∧ lineMass w P j x ≤ 1-w.p j a := by
    constructor
    · unfold diffSum
      exact (show w.p j a = if P (update x j a) ∧ ¬ Q (update x j a) then w.p j a else 0
        by rw [if_pos ⟨l,m⟩]).le.trans (single_le_sum
          (f := fun z => if P (update x j z) ∧ ¬ Q (update x j z) then w.p j z else 0)
          (fun i _ => by split <;> [exact (w.pos _ _).le;exact le_rfl]) (mem_univ a))
    · apply sub_le_sub_left
      exact (show w.p j a = if P (update x j a) then w.p j a else 0 by rw [if_pos l]).le.trans
        (single_le_sum (f := fun z => if P (update x j z) then w.p j z else 0)
          (fun i _ => by split <;> [exact (w.pos _ _).le;exact le_rfl]) (mem_univ a))
  obtain ⟨hc,ac⟩ := aux A B c u v
  obtain ⟨hd,bd⟩ := aux B A d r t
  have h := w.pair_sum j ne
  have hc' := w.pos j c
  have hd' := w.pos j d
  have pc : 0 < 1-w.p j c := by linarith
  have pd : 0 < 1-w.p j d := by linarith
  have bound := (mul_le_mul_of_nonneg_left (mul_le_mul ac bd (lm_nn w B j x) pc.le) hg).trans
    (((le_div_iff₀ (mul_pos pc pd)).mp low).trans
      (mul_le_mul hc hd hd'.le (diff_nn w A B j x)))
  rw [line_saving]
  linarith only [bound]
end Ferrers
