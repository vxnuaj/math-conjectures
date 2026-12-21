import Covering.EvenGraph

/-! The random-graph upper bound of Kuang and Wang. We use a raw
matrix plus its transpose, with a pivot entry changed in the raw matrix. -/
open Finset
noncomputable section
namespace Polar.Graph
variable {d : ℕ} {p i : Fin d} {T S : Finset (Fin d)}

def undirected (H : Adj d) : Adj d := fun i j => H i j + H j i

lemma simple (H : Adj d) : Simple (undirected H) :=
  ⟨fun _ _ => add_comm ..,fun _ => double _⟩

def toggle (i p : Fin d) (H : Adj d) : Adj d :=
  fun a b => if a = i ∧ b = p then H a b + 1 else H a b

lemma toggle_twice (i p : Fin d) : Function.Involutive (toggle i p) := by
  intro H
  funext a b
  by_cases hh : a = i ∧ b = p <;> simp [toggle,hh,add_assoc,double]

lemma toggle_act (H : Adj d) (hp : p ∈ S) (j : Fin d) (hj : j ≠ p) :
    act (undirected (toggle i p H)) (vector S) j =
      act (undirected H) (vector S) j + if j = i then 1 else 0 := by
  have hh (a : Fin d) : undirected (toggle i p H) j a * vector S a =
      undirected H j a * vector S a + if a = p then (if j = i then 1 else 0) else 0 := by
    by_cases h1 : j = i
    · subst j
      by_cases ha : a = p <;> simp [undirected,toggle,hj,ha,vector,hp]; ring
    simp [undirected,toggle,hj,h1]
  simp only [act,hh,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

open Classical in
def pass (S T : Finset (Fin d)) : Finset (Adj d) :=
  univ.filter fun H => ∀ j ∈ T, act (undirected H) (vector S) j = 0

lemma pass_iff {H : Adj d} : H ∈ pass S T ↔
    ∀ j ∈ T, act (undirected H) (vector S) j = 0 := by simp [pass]

lemma halves (hp : p ∈ S) (hpt : p ∉ T) (hi : i ∉ T) (hne : i ≠ p) :
    2*(pass S (insert i T)).card = (pass S T).card := by
  let P := fun H => act (undirected H) (vector S) i = 0
  have hh (H : Adj d) : toggle i p H ∈ pass S T ↔ H ∈ pass S T := by
    rw [pass_iff,pass_iff]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [toggle_act _ hp j (by rintro rfl; contradiction),if_neg (show j ≠ i by rintro rfl; contradiction),add_zero]
  have ne (H : Adj d) : P (toggle i p H) ↔ ¬P H := by
    unfold P
    rw [toggle_act _ hp _ hne,if_pos rfl]
    exact (by decide +kernel : ∀ u : F, u+1 = 0 ↔ ¬u = 0) _
  have he : pass S (insert i T) = (pass S T).filter P := by
    ext; simp [pass_iff,P,and_comm]
  have ha : (pass S T).filter P = ((pass S T).filter (fun x => ¬P x)).image (toggle i p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hp'⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(hh x).mpr hx,by simpa [ne] using hp'⟩,
        toggle_twice i p x⟩
    intro hx
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(hh H).mpr (mem_filter.mp hH).1,(ne H).mpr (mem_filter.mp hH).2⟩
  have heq := congrArg card ha
  rw [card_image_of_injective _ (toggle_twice i p).injective] at heq
  rw [he,two_mul]
  have hsum := card_filter_add_card_filter_not (s := pass S T) P
  rwa [← heq] at hsum

lemma half_power (hp : p ∈ S) (hpt : p ∉ T) :
    2^T.card*(pass S T).card = Fintype.card (Adj d) := by
  induction T using Finset.induction_on with
  | empty => simp [pass]
  | @insert i T hi ih =>
    simp only [mem_insert,not_or] at hpt
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,halves hp hpt.2 hi (Ne.symm hpt.1),ih hpt.2]

def accepts (S : Finset (Fin d)) := univ.filter fun H : Adj d => S ∈ evenSets (undirected H)

lemma count_graphs (S : Finset (Fin d)) :
    2^S.card * (accepts S).card ≤ 2 * Fintype.card (Adj d) := by
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have sub : accepts S ⊆ pass S (S.erase p) := by
      intro H hH
      have hh := (mem_filter.mp hH).2
      unfold evenSets at hh
      refine pass_iff.mpr fun j hj => (act_zero ..).mpr ?_
      exact (mem_filter.mp hh).2 j (mem_of_mem_erase hj)
    have h1 := half_power hp (notMem_erase p S)
    have h2 : S.card = (S.erase p).card + 1 := (card_erase_add_one hp).symm
    rw [h2,pow_succ',mul_assoc,← h1]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card sub))
  have he := card_le_univ (accepts S)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,pow_zero,one_mul]
  exact (card_le_univ _).trans (by omega)

end Polar.Graph
