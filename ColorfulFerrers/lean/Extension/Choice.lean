import Extension.Packing
import Extension.Distance
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
namespace Layer
variable {I J : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n) (w : Law (V I n)) (o : Point (V I n))

def chosen (b : J → Fin 2) (x : Point (V I n)) :=
  below k x ∨ ∃ j, site k (b j,j) = x

theorem choose_one (h : Anti k) (p : 0 < Hbox w o univ (family k)) (b : J → Fin 2) :
    Ample univ (chosen k b) := by
  let g := fun j => site k (b j,j)
  have c : Law.Code g := fun i _ _ e => (Prod.mk.inj (code k h i e)).2
  have f (j) : edge rank (below k) (g j) := fr k h _
  have hd := front_det w rank o _ (chosen k b) g (fun j l e => c (Classical.arbitrary I) (congrArg (Law.line _) e)) f (fun _ => Iff.rfl)
  have hh := front_lines w rank o _ (chosen k b) g c f (fun _ => Iff.rfl)
  have hp := front_lines w rank o _ (family k) (site k) (code k h) (fr k h) (fun _ => Iff.rfl)
  have hn : Hbox w o univ (chosen k b) ≠ 0 := by
    rw [hh]
    rw [hp] at p
    refine mul_ne_zero (left_ne_zero_of_mul p.ne') (prod_ne_zero_iff.mpr fun j _ => ?_)
    exact prod_ne_zero_iff.mp (right_ne_zero_of_mul p.ne') (b j,j) (mem_univ _)
  have e : Matrix.of (fun a b => entry w rank (g a) (g b)) =
      diagonal (fun a => entry w rank (g a) (g a)) := by
    ext i j
    rw [of_apply,diagonal_apply]
    by_cases eq : i = j
    · subst j;simp
    rw [if_neg eq]
    exact kill w rank _ _ (h i j eq)
  apply Or.resolve_left ((kernel_classification w o _).2.mp ?_) hn
  rw [hd,e,det_diagonal,hh,(kernel_classification w o _).2.mpr (.inr (base_ok k))]

omit [DecidableEq J] in
theorem choose_cost (h : Anti k) (b d : J → Fin 2) (ne : ∀ j, b j ≠ d j) :
    edits w (family k) (chosen k b) = ∑ j, wt w (site k (d j,j)) := by
  let f := fun j => site k (d j,j)
  have inj : Injective (site k) := injection _ (code k h)
  have fi : Injective f := fun _ _ e => (Prod.mk.inj (inj e)).2
  have diff (j) : ¬(family k (f j) ↔ chosen k b (f j)) := by
    intro e
    rcases e.mp (.inr ⟨(d j,j),rfl⟩) with l|⟨a,eq⟩
    · obtain ⟨i,t⟩ := earlier k h j l
      exact (lt_irrefl _ t).elim
    obtain ⟨bad,rfl⟩ := Prod.mk.inj (inj eq)
    exact ne _ bad
  unfold edits
  symm
  refine Fintype.sum_of_injective f fi _ _ (fun z nz => if_pos ?_) (fun j => if_neg (diff j) |>.symm)
  constructor
  · rintro (l|⟨⟨a,j⟩,e⟩)
    · exact .inl l
    have g : a ≠ d j := fun h => nz ⟨j,by rw [← e,h]⟩
    have eq : a = b j := by
      have := ne j
      omega
    exact .inr ⟨j,by rw [← eq,e]⟩
  rintro (l|⟨j,e⟩)
  · exact .inl l
  exact .inr ⟨(b j,j),e⟩
end Layer
end Ferrers.Stab
