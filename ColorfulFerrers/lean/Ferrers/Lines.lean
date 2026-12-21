import Ferrers.Gap
noncomputable section
namespace Ferrers.Law
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {J : Type} [Fintype J] (w : Law V)

/-- A line is identified by the tuple of labels away from its axis. -/
def line (i : I) (x : Point V) := fun k : {j // j ≠ i} => x k.val

def H (x : J → Point V) : ℝ :=
  ∏ i, ∏ l ∈ univ.image (fun j => line i (x j)),
    (1 - ∑ j, if line i (x j) = l then w.p i (x j i) else 0)

def Code (x : J → Point V) := ∀ i, Function.Injective (fun j => line i (x j))

theorem H_code {x : J → Point V} (hx : Code x) : w.H x = w.diagProd univ x := by
  classical
  unfold H diagProd
  rw [prod_comm (s := (univ : Finset J))]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_image (hx i).injOn]
  refine prod_congr rfl fun j _ => ?_
  simp [(hx i).eq_iff]

theorem code_gap (g : I → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hl : ∀ i (a b : V i), a ≠ b → g i ≤ w.odds i a b)
    {n : ℕ} (x : Fin (n+2) → Point V) (hx : Code x) :
    (w.gram univ x).det ≤ (1 - ∏ i, g i) * w.H x := by
  rw [H_code w hx]
  exact w.loss _ g hg hl x

theorem sharp [Nontrivial I] [∀ i, Nontrivial (V i)] :
    ∃ (g : I → ℝ) (x : Fin 2 → Point V), Code x ∧ 0 < w.H x ∧
      (∀ i, 0 < g i ∧ g i ≤ 1 ∧ x 0 i ≠ x 1 i ∧ g i = w.odds i (x 0 i) (x 1 i) ∧
        ∀ a b, a ≠ b → g i ≤ w.odds i a b) ∧
      (w.gram univ x).det / w.H x = 1 - ∏ i, g i := by
  obtain ⟨a,b,h⟩ := w.minima
  let x : Fin 2 → Point V := ![a,b]
  have ne (i : I) : x 0 i ≠ x 1 i := (h i).1
  have hc : Code x := by
    intro i
    obtain ⟨k,hk⟩ := exists_ne i
    have bad : line i (x 0) ≠ line i (x 1) := fun eq => ne k (congrFun eq ⟨k,hk⟩)
    intro m n
    fin_cases m <;> fin_cases n
    · exact fun _ => rfl
    · exact fun h => (bad h).elim
    · exact fun h => (bad h.symm).elim
    · exact fun _ => rfl
  have hp : 0 < w.H x := by
    rw [H_code w hc]
    refine prod_pos fun j _ => prod_pos fun i _ => ?_
    have ht := w.pair_sum i (ne i)
    have ha := w.pos i (x 0 i)
    have hb := w.pos i (x 1 i)
    fin_cases j
    · change 0 < 1 - w.p i (x 0 i)
      linarith
    · change 0 < 1 - w.p i (x 1 i)
      linarith
  refine ⟨fun i => w.odds i (x 0 i) (x 1 i), x, hc, hp, fun i =>
    ⟨(w.bounds i (ne i)).1, (w.bounds i (ne i)).2, ne i, rfl, (h i).2⟩, ?_⟩
  rw [two, ← H_code w hc, mul_div_cancel_right₀ _ hp.ne']
  simp [corr, ne]

end Ferrers.Law
