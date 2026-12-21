import Ferrers.Grid

open Finset Function
open scoped Classical
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
 (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V)

theorem Hbox_eq (P : Rel V) :
    Hbox (normal w hw) o univ P = density (normal w hw) o univ P := by
  let p := normal w hw
  unfold Hbox density
  rw [grid_full]
  refine prod_congr rfl fun i _ => ?_
  have char (x : Point V) : x ∈ grid o (univ.erase i) ↔ x i = o i := by
    simp [on_grid]
  have up (x : Point V) (a : V i) : Law.line i (update x i a) = Law.line i x := by
    funext k; exact update_of_ne k.property _ _
  have same (x y : Point V) (h : Law.line i x = Law.line i y) (hi : x i = y i) : x = y := by
    funext j
    by_cases e : j = i
    · subst j; exact hi
    · exact congrFun h ⟨j,e⟩
  refine prod_bij (fun x _ => Law.line i x) (fun x _ => mem_image_of_mem _ (mem_univ x))
    (fun x hx y hy e => same x y e (((char x).mp hx).trans ((char y).mp hy).symm)) ?_ ?_
  · intro l hl
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    exact ⟨update x i (o i), (char _).mpr (update_self _ _ _), up _ _⟩
  intro x _
  have tot : ∑ a, p.p i a = 1 := by
    simp only [p, normal, ← sum_div]
    exact div_self (sum_pos (fun a _ => hw i a) univ_nonempty).ne'
  have sub : lineMass p P i x = ∑ a, if ¬P (update x i a) then p.p i a else 0 := by
    unfold lineMass
    rw [← tot, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases e : P (update x i a) <;> simp [e]
  rw [sub, ← sum_filter, ← sum_filter]
  refine sum_bij (fun a _ => update x i a) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,up _ _,(mem_filter.mp ha).2⟩
  · intro a _ b _ e
    simpa using congrFun e i
  · intro y hy
    obtain ⟨e,hn⟩ := (mem_filter.mp hy).2
    have he : update x i (y i) = y := same _ _ ((up _ _).trans e.symm) (update_self _ _ _)
    exact ⟨y i,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩
  · intro a _
    rw [update_self]

theorem minor_density (P : Rel V) :
    minor (normal w hw) o univ P ≤ density (normal w hw) o univ P :=
  (kernel_bound o univ (normal w hw) P).trans_eq (Hbox_eq w hw o P)
end Ferrers
