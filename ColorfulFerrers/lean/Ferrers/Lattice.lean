import Ferrers.Trees
open Finset Function
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def marginal (f : Point V → ℤ) (i : I) (x : Point V) :=
  ∑ a, f (update x i a)

def readRidge (z : Ridge V → ℤ) (i : I) (x : Point V) :=
  z ⟨i,Law.line i x⟩

/-- The next boundary after the row sign change, written as equality of
the two sums at each twice-deleted tuple. -/
def Cycle (z : Ridge V → ℤ) :=
  ∀ i j : I, i ≠ j → ∀ x, marginal (readRidge z i) j x = marginal (readRidge z j) i x

omit [Fintype I] [∀ i, DecidableEq (V i)] in
theorem commute (f : Point V → ℤ) {i j : I} (ne : i ≠ j) (x : Point V) :
    marginal (marginal f i) j x = marginal (marginal f j) i x := by
  unfold marginal
  rw [sum_comm]
  simp only [update_comm ne]

omit [Fintype I] in
theorem fill (o : Point V) (z : Ridge V → ℤ) (hz : Cycle z) (s : Finset I) :
    ∃ f : Point V → ℤ, ∀ i ∈ s, marginal f i = readRidge z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf⟩ := ih
    let r : Point V → ℤ := fun x => readRidge z i x - marginal f i x
    have const (x : Point V) (a : V i) : r (update x i a) = r x := by
      have he : Law.line i (update x i a) = Law.line i x := by
        funext k; exact update_of_ne k.property _ _
      simp [r, readRidge, he, marginal]
    refine ⟨fun x => f x + if x i = o i then r x else 0, ?_⟩
    intro j hj
    funext x
    rcases mem_insert.mp hj with rfl|mem
    · simp only [marginal, sum_add_distrib, update_self, const]
      simp [r, marginal]
    · have ne : i ≠ j := fun e => hi (e.symm ▸ mem)
      have zero : ∑ a, r (update x j a) = 0 := by
        simp only [r, sum_sub_distrib]
        change marginal (readRidge z i) j x - marginal (marginal f i) j x = 0
        rw [commute f ne, hf j mem, hz i j ne, sub_self]
      rw [← hf j mem]
      unfold marginal
      simp only [sum_add_distrib, update_of_ne ne]
      by_cases h : x i = o i <;> simp [h,zero]

theorem read_sum (f : Point V → ℤ) (i : I) :
    readRidge (∑ x, f x • col ℤ x) i = marginal f i := by
  funext y
  let e := Equiv.piSplitAt i V
  have inv (a : V i) : e.symm (a,Law.line i y) = update y i a := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact (update_self _ _ _).symm
    · funext k; exact (update_of_ne k.property _ _).symm
  have line (a : V i) (l : (j : {k // k ≠ i}) → V j.val) :
      Law.line i (e.symm (a,l)) = l := congrArg Prod.snd (e.apply_symm_apply (a,l))
  unfold readRidge
  rw [← e.symm.sum_comp (fun x => f x • col ℤ x), Fintype.sum_prod_type]
  simp [Finset.sum_apply, col, line, inv, marginal]

/-- Exactness over the integers, including the reduced augmentation for two colors. -/
theorem cycle_lattice (o : Point V) (z : Ridge V → ℤ) :
    z ∈ Submodule.span ℤ (Set.range (col (V := V) ℤ)) ↔ Cycle z := by
  rw [Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨f,rfl⟩ i j ne x
    rw [read_sum, read_sum, commute f ne]
  · intro hz
    obtain ⟨f,h⟩ := fill o z hz univ
    refine ⟨f, ?_⟩
    funext l
    obtain ⟨i,l⟩ := l
    let e := Equiv.piSplitAt i V
    let x := e.symm (o i, l)
    have he : Law.line i x = l := congrArg Prod.snd (e.apply_symm_apply (o i,l))
    have hh := congrFun ((read_sum f i).trans (h i (mem_univ i))) x
    unfold readRidge at hh
    rwa [he] at hh
end Ferrers
