import Covering.Columns

/-! Fibers of the two triples at each clone, including all auxiliary
triples in the comparison. -/
open Finset Real
namespace Covers.Product.Column
noncomputable section
open Point
variable {I C : Type} [DecidableEq I] [DecidableEq C] (e : I → ℕ) (L : I → C)

def label (c : C) (j : Edge e C) :=
  (graph e L j).val.map (color e c)

lemma key (c : C) (s : Clone e) (j : Bool) :
    label e L c (.inl (s,j)) =
    ({y (if j then L s.1 else c),p,u (first e s.1)} : Multiset (V e C)) := by
  cases j <;> simp [label,graph,color]

lemma separate (c : C) (s) (T : Aux e C) :
    label e L c (.inl s) ≠ label e L c (.inr T) := by
  rcases s with ⟨s,b⟩
  intro he
  have hp : p ∈ label e L c (.inr T) := he ▸ (by simp [key] : p ∈ label e L c (.inl (s,b)))
  have hu : u (first e s.1) ∈ label e L c (.inr T) := he ▸
    (by simp [key] : u (first e s.1) ∈ label e L c (.inl (s,b)))
  rcases T with ⟨_,hT⟩
  cases hT with
  | pin a b h => simp [label,graph,h,color] at hu
  | link a b h t => simp [label,graph,h,color] at hp
  | cross a s t h =>
    have h' : s ≠ t := fun E => h (congrArg Sigma.fst E)
    simp [label,graph,h',color] at hp

lemma same_aux (c d : C) (T : Aux e C) : label e L c (.inr T) = label e L d (.inr T) := by
  rcases T with ⟨_,hT⟩
  cases hT with
  | pin a b h => simp [label,graph,h,color]
  | link a b h t => simp [label,graph,h,color]
  | cross a s t h =>
    have h' : s ≠ t := fun E => h (congrArg Sigma.fst E)
    simp [label,graph,h',color]

lemma key_eq (c : C) (s t : Clone e) (j k : Bool) :
    label e L c (.inl (s,j)) = label e L c (.inl (t,k)) ↔
      s.1 = t.1 ∧ (L t.1 = c ∨ j = k) := by
  rw [key,key]
  constructor
  · intro h
    have hu : u (first e s.1) ∈
        ({y (if k then L t.1 else c),p,u (first e t.1)} : Multiset (V e C)) :=
      h ▸ (by simp : u (first e s.1) ∈
        ({y (if j then L s.1 else c),p,u (first e s.1)} : Multiset (V e C)))
    simp [(first_inj e).eq_iff] at hu
    refine ⟨hu,?_⟩
    rw [hu] at h
    cases j <;> cases k <;> simp [Multiset.cons_inj_left] at h ⊢
    · exact h.symm
    · exact h
  rintro ⟨h,h'|rfl⟩
  · simp [h,h']
  · rw [h]

variable [Fintype I] [Fintype C]
open Classical

lemma aux_equal (c d : C) (T : Aux e C) :
    logMultiplicity (graph e L) (color e c) (.inr T) =
    logMultiplicity (graph e L) (color e d) (.inr T) := by
  change log (Cap.fiber (label e L c) (label e L c (.inr T))).card =
    log (Cap.fiber (label e L d) (label e L d (.inr T))).card
  congr 3
  ext j
  rw [Cap.mem_fiber,Cap.mem_fiber]
  cases j with
  | inl s => simp [separate]
  | inr S => rw [same_aux e L c d S,same_aux e L c d T]

lemma key_card (c : C) (t : Clone e) (k : Bool) :
    counts (graph e L) (color e c) (.inl (t,k)) =
      2^e t.1 * (if L t.1 = c then 2 else 1) := by
  change (Cap.fiber (label e L c) (label e L c (.inl (t,k)))).card = _
  rw [Cap.fiber,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hh (s : Aux e C) : label e L c (.inr s) ≠ label e L c (.inl (t,k)) :=
    (separate e L c _ _).symm
  simp only [hh, if_false,sum_const_zero,add_zero,key_eq]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  by_cases h : L t.1 = c
  · simp [h,mul_add,sum_add_distrib,mul_two]
  cases k <;> simp [h]

end
end Covers.Product.Column
