/- Both counterexamples against the original quantifiers. -/
import Msverify.Counterexample.NineSmall

namespace Msverify.Nine

open Node Case C1 Link Spur Finset

def entrances (r : Case) : Fin (count r) ⊕ Fin (extra r) → Arc r
  | .inl i => link i e0
  | .inr i => spur i f0

theorem bound {r : Case} (p : Routes r) :
    ∃ a, high r + 1 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  let y := fun i => load p (entrances r i)
  have ht : ∑ i, y i = high r := by
    rw [Fintype.sum_sum_type]
    exact neg_injective (sink_load p center)
  have hp := params r
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, y i ≠ 0 by rw [ht]; linarith)
  have hlo : low r ≤ y i := (quantum p _).resolve_left hi
  have hun : y i = high r := by
    rw [← ht,sum_eq_single i]
    · intro j _ hne
      by_contra hj
      have hj' : low r ≤ y j := (quantum p _).resolve_left hj
      have hle := sum_le_sum_of_subset_of_nonneg (f:=y)
        (subset_univ {j,i}) (fun _ _ _ => nonnegative p _)
      rw [sum_pair hne,ht] at hle
      linarith
    · simp
  rcases i with i|i
  · exact large_excluded p h i hun
  cases r
  · exact little_excluded p h i hun
  · exact Fin.elim0 i

def number : Case → ℕ
  | nine => 9
  | ten => 10

instance (r : Case) : NeZero (number r) := by cases r <;> constructor <;> decide

theorem card_index (r : Case) : Fintype.card (Index r) = number r := by
  have h : Fintype.card Letter = 3 := by decide
  have hh : Fintype.card Pair = 2 := by decide
  simp only [Index,Fintype.card_sum,Fintype.card_prod,h,hh,Fintype.card_fin]
  cases r <;> decide

noncomputable def labels (r : Case) : Fin (number r) ≃ Index r :=
  (Fintype.equivFinOfCardEq (card_index r)).symm

variable (r : Case)

theorem distinct : Function.Injective (sink ∘ labels r) :=
  fun _ _ h => (labels r).injective (Node.sink.inj h)

theorem off (j : Fin (number r)) : (sink ∘ labels r) j ≠ source := by simp

theorem equation :
    EquationOne tail head source (sink ∘ labels r) (demand ∘ labels r) x := by
  rw [equationOne_iff (distinct r) (off r)]
  refine ⟨(balanced r).1,fun v => ?_⟩
  rw [(balanced r).2 v]
  exact (Equiv.sum_comp (labels r)
    (fun i => realEndpointBalance source (sink i) (demand i) v)).symm

theorem maximum : largest (demand ∘ labels r) = high r := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => (bounds _).2)
  · have h := Finset.le_sup' (demand ∘ labels r) (Finset.mem_univ ((labels r).symm center))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h

theorem discrepancy (q : Routing tail head source (sink ∘ labels r)) :
    ∃ a, high r + 1 ≤ |routingLoad tail head (demand ∘ labels r) q a - x a| := by
  let P := fun j : Index r => DirectedPath tail head source (sink j)
  let p : Routes r := Equiv.piCongrLeft P (labels r) q
  have ep (i) : p (labels r i) = q i := Equiv.piCongrLeft_apply_apply P (labels r) q i
  obtain ⟨a,h⟩ := bound p
  have he : routingLoad tail head demand p a =
      routingLoad tail head (demand ∘ labels r) q a := by
    unfold routingLoad
    rw [← Equiv.sum_comp (labels r) (fun j => demand j * ((p j).flow a : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [ep]; rfl
  exact ⟨a,he ▸ h⟩

theorem failure : Fails tail head source (sink ∘ labels r) (demand ∘ labels r) x := by
  intro q
  obtain ⟨a,ha⟩ := discrepancy r q
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! hh
  have hg : high r < high r + 1 := by linarith
  exact (not_le.mpr (hg.trans_le ha)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem counterexample : CounterexampleAt (number r) := by
  exact ⟨Node r,Arc r,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink ∘ labels r,demand ∘ labels r,x,
    (ranked_iff_acyclic _ _).mp (dag r),distinct r,off r,
    fun i => (params r).1.trans_le (bounds (labels r i)).1,equation r,failure r⟩

theorem first_bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 9 :=
  ⟨C1.bounds.1,(failure_iff_ge 9).mp (counterexample nine)⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 9 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp ((counterexample nine).mono hn)

end Msverify.Nine
