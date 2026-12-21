/- The three-entrance construction against the C1 quantifiers. -/
import Msverify.Counterexample.TwelveBound

namespace Msverify.Twelve
open Node C1
open Reduce (Letter)

theorem card_index : Fintype.card Index = 12 := by
  have h : Fintype.card Letter = 5 := by decide
  have hh : Fintype.card House = 3 := by decide
  simp [Index,Fintype.card_sum,Fintype.card_prod,h,hh]

noncomputable def labels : Fin 12 ≃ Index :=
  (Fintype.equivFinOfCardEq card_index).symm

theorem distinct : Function.Injective (sink ∘ labels) :=
  fun _ _ h => labels.injective (Node.sink.inj h)

theorem off (j : Fin 12) : (sink ∘ labels) j ≠ source := by simp

theorem equation :
    EquationOne tail head source (sink ∘ labels) (demand ∘ labels) x := by
  rw [equationOne_iff distinct off]
  refine ⟨balanced.1,fun v => ?_⟩
  rw [balanced.2 v]
  exact (Equiv.sum_comp labels
    (fun i => realEndpointBalance source (sink i) (demand i) v)).symm

theorem maximum : largest (demand ∘ labels) = 137 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => (demand_bounds _).2)
  · have h := Finset.le_sup' (demand ∘ labels) (Finset.mem_univ (labels.symm center))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h

theorem discrepancy (r : Routing tail head source (sink ∘ labels)) :
    ∃ a, 138 ≤ |routingLoad tail head (demand ∘ labels) r a - x a| := by
  let P := fun j : Index => DirectedPath tail head source (sink j)
  let p : Routes := Equiv.piCongrLeft P labels r
  have ep (i) : p (labels i) = r i := Equiv.piCongrLeft_apply_apply P labels r i
  obtain ⟨a,h⟩ := bound p
  have he : routingLoad tail head demand p a =
      routingLoad tail head (demand ∘ labels) r a := by
    unfold routingLoad
    rw [← Equiv.sum_comp labels (fun j => demand j * ((p j).flow a : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [ep]; rfl
  exact ⟨a,he ▸ h⟩

theorem failure : Fails tail head source (sink ∘ labels) (demand ∘ labels) x := by
  intro r
  obtain ⟨a,ha⟩ := discrepancy r
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! hh
  have hg : (137 : ℝ) < 138 := by norm_num
  exact (not_le.mpr (hg.trans_le ha)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem twelve : CounterexampleAt 12 := by
  exact ⟨Node,Arc,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink ∘ labels,demand ∘ labels,x,
    (ranked_iff_acyclic _ _).mp dag,distinct,off,
    fun i => lt_of_lt_of_le (by norm_num) (demand_bounds (labels i)).1,equation,failure⟩

end Msverify.Twelve
