/- Complemented family with 4*k+3 destinations against the exact C1 question. -/
import Msverify.Counterexample.ComplementBound

namespace Msverify.Complement
open Node C1

variable {k : ℕ}

theorem card_index (k : ℕ) : Fintype.card (Index k) = 4*k+3 := by
  simp [Index,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def labels (k : ℕ) : Fin (4*k+3) ≃ Index k :=
  (Fintype.equivFinOfCardEq (card_index k)).symm

theorem distinct : Function.Injective (sink ∘ labels k) :=
  fun _ _ h => (labels k).injective (Node.sink.inj h)

theorem off (j : Fin (4*k+3)) : (sink ∘ labels k) j ≠ source := by
  simp

theorem equation (hk : 2 ≤ k) :
    EquationOne tail head source (sink ∘ labels k) (demand ∘ labels k) x := by
  rw [equationOne_iff distinct off]
  refine ⟨(balanced hk).1,fun v => ?_⟩
  rw [(balanced hk).2 v]
  exact (Equiv.sum_comp (labels k)
    (fun i => realEndpointBalance source (sink i) (demand i) v)).symm

theorem maximum (hk : 2 ≤ k) : largest (demand ∘ labels k) = D k := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => (demand_bounds hk _).2.2.1)
  · let j : Index k := outer 0 true
    have h := Finset.le_sup' (demand ∘ labels k) (Finset.mem_univ ((labels k).symm j))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h

theorem discrepancy (hk : 2 ≤ k)
    (r : Routing tail head source (sink ∘ labels k)) :
    ∃ e, gap k ≤ |routingLoad tail head (demand ∘ labels k) r e - x e| := by
  let P := fun j : Index k => DirectedPath tail head source (sink j)
  let p : Routes k := Equiv.piCongrLeft P (labels k) r
  have ep (i) : p (labels k i) = r i := Equiv.piCongrLeft_apply_apply P (labels k) r i
  obtain ⟨e,h⟩ := bound p hk
  have he : routingLoad tail head demand p e =
      routingLoad tail head (demand ∘ labels k) r e := by
    unfold routingLoad
    rw [← Equiv.sum_comp (labels k) (fun j => demand j * ((p j).flow e : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [ep]; rfl
  exact ⟨e,he ▸ h⟩

theorem failure (hk : 3 ≤ k) :
    Fails tail head source (sink ∘ labels k) (demand ∘ labels k) x := by
  intro r
  have h2 : 2 ≤ k := by omega
  obtain ⟨e,he⟩ := discrepancy h2 r
  refine ⟨e,?_⟩
  rw [maximum h2]
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hg : D k < gap k := by unfold D gap; linarith
  by_contra! hh
  exact (not_le.mpr (hg.trans_le he)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem family (hk : 3 ≤ k) : CounterexampleAt (4*k+3) := by
  have h2 : 2 ≤ k := by omega
  exact ⟨Node k,Arc k,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink ∘ labels k,demand ∘ labels k,x,
    (ranked_iff_acyclic _ _).mp dag,distinct,off,
    fun i => (demand_bounds h2 (labels k i)).1,equation h2,failure hk⟩

theorem fifteen : CounterexampleAt 15 := family (k := 3) le_rfl

end Msverify.Complement
