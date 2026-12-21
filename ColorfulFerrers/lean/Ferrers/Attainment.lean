import Ferrers.Bridge
open Matrix Finset Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {J : Type} [Fintype J]
 (p : Law V) (o : Point V) (x : J → Point V)

theorem code_lines (hc : Law.Code x) :
    Hbox p o univ (fun z => z ∈ Set.range x) = p.H x := by
  rw [Law.H_code p hc]
  unfold Law.diagProd Hbox
  rw [prod_comm (s := (univ : Finset J))]
  refine prod_congr rfl fun i _ => ?_
  let f := fun j => update (x j) i (o i)
  have hf (j) : Law.line i (f j) = Law.line i (x j) := by
    funext k; exact update_of_ne k.property _ _
  have inj : Injective f := fun a b h => hc i (by dsimp; rw [← hf,← hf b,h])
  have he : univ.image f ⊆ grid o (univ.erase i) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simp [on_grid,f]
  have outside (y) (hy : y ∈ grid o (univ.erase i)) (out : y ∉ univ.image f) :
      lineMass p (fun z => z ∈ Set.range x) i y = 1 := by
    have ne (a : V i) : update y i a ∉ Set.range x := by
      rintro ⟨j,hj⟩
      have h : y i = o i := (on_grid _ _ _).mp hy i (by simp)
      exact out (mem_image.mpr ⟨j,mem_univ _, by simp [f,hj,← h]⟩)
    simp [lineMass,ne]
  rw [← prod_subset he outside,prod_image inj.injOn]
  refine prod_congr rfl fun j _ => ?_
  have iff (a : V i) : update (f j) i a ∈ Set.range x ↔ a = x j i := by
    constructor
    · rintro ⟨k,hk⟩
      have eq : k = j := hc i (by
        dsimp; rw [hk,← hf j]
        funext t
        exact update_of_ne t.property _ _)
      subst k
      simpa using (congrFun hk i).symm
    · rintro rfl; exact ⟨j,by simp [f]⟩
  simp [lineMass,iff]

theorem code_minor [DecidableEq J] (hx : Injective x) :
    minor p o univ (fun z => z ∈ Set.range x) = (p.gram univ x).det := by
  generalize he : (fun z => z ∈ Set.range x) = P
  unfold minor
  rw [grid_full]
  let T := univ.filter P
  let f : J → T := fun j => ⟨x j,mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact Set.mem_range_self _⟩⟩
  have bij : Bijective f := by
    constructor
    · exact fun _ _ he => hx (congrArg Subtype.val he)
    · intro y
      obtain ⟨j,hj⟩ := (show y.val ∈ Set.range x from by have m := (mem_filter.mp y.property).2; rw [← he] at m; exact m)
      exact ⟨j,Subtype.ext hj⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f bij)]
  rfl

variable [Nontrivial I] [∀ i, Nontrivial (V i)]
theorem sharp_tree (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) :
    let q := normal w hw
    ∃ (g : I → ℝ) (y : Fin 2 → Point V), Law.Code y ∧
      (∀ i, 0 < g i ∧ g i ≤ 1 ∧ y 0 i ≠ y 1 i ∧ g i = q.odds i (y 0 i) (y 1 i) ∧
        ∀ a b, a ≠ b → g i ≤ q.odds i a b) ∧
      0 < density q o univ (fun z => z ∈ Set.range y) ∧
      (mass w (fun z => z ∈ Set.range y) / mass w (fun _ => False)) /
        density q o univ (fun z => z ∈ Set.range y) = 1 - ∏ i, g i := by
  let q := normal w hw
  obtain ⟨g,y,hc,hp,hg,he⟩ := q.sharp
  have inj : Injective y := fun _ _ h => hc (Classical.arbitrary I) (by dsimp; rw [h])
  have hd := (Hbox_eq w hw o (fun z => z ∈ Set.range y)).symm.trans (code_lines q o y hc)
  refine ⟨g,y,hc,hg,hp.trans_eq hd.symm,?_⟩
  rw [bridge w hw o,code_minor _ _ y inj,hd]
  exact he
end Ferrers
