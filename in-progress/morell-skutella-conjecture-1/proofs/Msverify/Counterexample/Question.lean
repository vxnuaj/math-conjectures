/- Theorem 17 against the exact published conjecture formalized in Msverify.Question. -/
import Msverify.Counterexample.Bound

namespace Msverify.BLRT
open Node C1

variable {k : ℕ}

theorem card_index (k : ℕ) : Fintype.card (Index k) = 4*k+1 := by
  simp [Index,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def labels (k : ℕ) : Fin (4*k+1) ≃ Index k :=
  (Fintype.equivFinOfCardEq (card_index k)).symm

theorem distinct : Function.Injective (sink ∘ labels k) :=
  fun _ _ h => (labels k).injective (Node.sink.inj h)

theorem off (j : Fin (4*k+1)) : (sink ∘ labels k) j ≠ source := by
  simp

theorem equation (hk : 3 ≤ k) :
    EquationOne tail head source (sink ∘ labels k) (demand ∘ labels k) x := by
  rw [equationOne_iff distinct off]
  refine ⟨(balanced hk).1,fun v => ?_⟩
  rw [(balanced hk).2 v]
  exact (Equiv.sum_comp (labels k)
    (fun i => realEndpointBalance source (sink i) (demand i) v)).symm

theorem maximum (hk : 3 ≤ k) : largest (demand ∘ labels k) = D k := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => (demand_bounds hk _).2.2.1)
  · let j : Index k := center 0
    have h := Finset.le_sup' (demand ∘ labels k) (Finset.mem_univ ((labels k).symm j))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h

theorem discrepancy (hk : 3 ≤ k)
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

theorem failure (hk : 4 ≤ k) :
    Fails tail head source (sink ∘ labels k) (demand ∘ labels k) x := by
  intro r
  have h3 : 3 ≤ k := by omega
  obtain ⟨e,he⟩ := discrepancy h3 r
  refine ⟨e,?_⟩
  rw [maximum h3]
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hg : D k < gap k := by unfold D gap; linarith
  by_contra! hh
  exact (not_le.mpr (hg.trans_le he)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem family (hk : 4 ≤ k) : CounterexampleAt (4*k+1) := by
  have h3 : 3 ≤ k := by omega
  exact ⟨Node k,Arc k,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink ∘ labels k,demand ∘ labels k,x,
    (ranked_iff_acyclic _ _).mp dag,distinct,off,
    fun i => (demand_bounds h3 (labels k i)).1,equation h3,failure hk⟩

theorem seventeen : CounterexampleAt 17 := family (k := 4) le_rfl

theorem refutation : ¬ ConjectureOne :=
  C1.negation.mpr ⟨16,seventeen⟩

theorem limit (c : ℝ) (hc : c < 9/8) :
    ∃ k : ℕ, 4 ≤ k ∧
      ∀ r : Routing tail head source (sink ∘ labels k),
        ∃ e, c * largest (demand ∘ labels k) <
          |routingLoad tail head (demand ∘ labels k) r e - x e| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / (9-8*c))
  let k := n + 4
  have hk : 4 ≤ k := by unfold k; omega
  have h3 : 3 ≤ k := by omega
  have hlt : c * D k < gap k := by
    have hpos : 0 < 9-8*c := by linarith
    have h : 3 / (9-8*c) < k := hn.trans_le (by exact_mod_cast (show n ≤ k by omega))
    unfold gap D
    linarith [(div_lt_iff₀ hpos).mp h]
  refine ⟨k,hk,fun r => ?_⟩
  rw [maximum h3]
  obtain ⟨e,he⟩ := discrepancy h3 r
  exact ⟨e,hlt.trans_le he⟩


end Msverify.BLRT
