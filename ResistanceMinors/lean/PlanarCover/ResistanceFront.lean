module
public import PlanarCover.ResistanceLocal
/-! Only the two fronts of the wired sets interact with the remaining
interior. The minimum free energy is the local minimum. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Five
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {A B F H : Finset V}

lemma local_free {f : V → ℚ} (p : Slabs.Fixed A B f) :
    total G (bill (A ∪ B)ᶜ F H f) ≤ E G f - total G (tag A B) := by
  have z : total G (free A B f) = E G f - total G (tag A B) := by
    simp only [total,free,E,sum_sub_distrib]
  rw [← z]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold bill
  split
  next t =>
    have a : x ∉ A ∧ x ∉ B ∨ y ∉ A ∧ y ∉ B := by
      simp only [active,mem_compl,mem_union,not_or] at t
      tauto
    unfold free tag
    rw [if_neg (by tauto),sub_zero]
  exact p.nn _ _

/-- The displayed front sets may even be enlarged within each terminal. -/
theorem front_minimum (sym : Sym G) (dis : Disjoint A B) (s : F ⊆ A) (t : H ⊆ B)
    (fr : Rim G A ∅ F) (hr : Rim G B ∅ H) :
    IsLeast {v : ℝ | ∃ f, Wired.Trial A B f ∧ dir G f - (total G (tag A B):ℝ)/2 = v}
      (localValue G (A ∪ B)ᶜ F H) := by
  obtain ⟨f,h,a⟩ := Wired.solve_components sym dis
  let g : V → ℝ := fun x => f x
  let U := (A ∪ B)ᶜ
  have d : localValue G U F H ≤ dir G g - (total G (tag A B):ℝ)/2 := by
    have q : Trial G U F H (E G f - total G (tag A B)) :=
      ⟨f,h.range,fun _ i => h.one _ (s i),fun _ i => h.zero _ (t i),local_free h⟩
    have b := trial_le q
    rw [Rat.cast_sub,sub_div,cast_energy] at b
    exact b
  obtain ⟨M,u,b⟩ := (local_minimum sym ((dis.mono_left s).mono_right t) U).2
  obtain ⟨w,j,l,z⟩ := BudgetOn.ofTrial G sym dis fr hr u le_rfl
  have e : Wired.Boundary A B (fun x => (w x:ℝ)) :=
    ⟨fun x i => by simp [j x i],fun x i => by simp [l x i]⟩
  have lim := a.optimal sym e
  have r : (E G w:ℝ) ≤ (M:ℝ)+(total G (tag A B):ℝ) := by exact_mod_cast z
  have v : dir G g - (total G (tag A B):ℝ)/2 ≤ localValue G U F H := by
    rw [b]
    rw [cast_energy] at r
    change dir G g ≤ _ at lim
    unfold dir at lim ⊢
    linarith only [lim,r]
  refine ⟨⟨g,cast_fixed h,v.antisymm d⟩,?_⟩
  rintro _ ⟨h,p,rfl⟩
  exact d.trans (sub_le_sub_right (a.optimal sym p.toBoundary) _)

end Cover.Voltage.Five
end
