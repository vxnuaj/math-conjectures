import RepairDirection
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable [DecidableEq I] {X Y : Board J I} {a : I}

def scale (I : Type) [Fintype I] : ℝ := 2*((Fintype.card I:ℝ)-1)

theorem crossing (same : ∀ j, col X j = col Y j)
    (pos : row Y a < row X a) (R : Finset I) (ha : a ∈ R)
    (all : ∀ i ∈ R, row Y i ≤ row X i) :
    ∃ b ∈ R, ∃ c ∉ R, ∃ j, Y j b < X j b ∧ X j c < Y j c := by
  have strict := sum_lt_sum all ⟨a,ha,pos⟩
  unfold row at strict
  rw [sum_comm,sum_comm (s := R)] at strict
  obtain ⟨j,_,h⟩ := exists_lt_of_sum_lt strict
  obtain ⟨b,hb,he⟩ := exists_lt_of_sum_lt h
  have t : ∑ i ∈ Rᶜ, X j i < ∑ i ∈ Rᶜ, Y j i := by
    have e := same j
    rw [col,col,← sum_add_sum_compl R,← sum_add_sum_compl R (Y j)] at e
    linarith only [h,e]
  obtain ⟨c,hc,ne⟩ := exists_lt_of_sum_lt t
  exact ⟨b,hb,c,mem_compl.mp hc,j,he,ne⟩

/-- A cut argument with a cardinality budget. Reachability is certified
by the signed direction itself, so repeated columns cause no difficulty. -/
theorem path (same : ∀ j, col X j = col Y j) (pos : row Y a < row X a) :
    ∃ b, row X b < row Y b ∧ ∃ D, Path X Y a b D ∧ length D ≤ scale I := by
  classical
  let ok (R : Finset I) := a ∈ R ∧
    ∀ b ∈ R, ∃ D, Path X Y a b D ∧ length D + 2 ≤ 2*(R.card:ℝ)
  let F := univ.filter ok
  have init : ({a} : Finset I) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩
    intro b hb
    obtain rfl := mem_singleton.mp hb
    exact ⟨0,emptyPath _ _ _,by simp [length]⟩
  obtain ⟨R,hr,maximal⟩ := exists_max_image F Finset.card ⟨_,init⟩
  obtain ⟨ha,reach⟩ := (mem_filter.mp hr).2
  by_cases e : ∃ b ∈ R, row X b < row Y b
  · obtain ⟨b,hb,neg⟩ := e
    obtain ⟨D,hd,bd⟩ := reach b hb
    refine ⟨b,neg,D,hd,?_⟩
    unfold scale
    linarith only [bd,(Nat.cast_le.mpr (card_le_univ R) : (R.card:ℝ) ≤ Fintype.card I)]
  push Not at e
  obtain ⟨b,hb,c,hc,j,h1,h2⟩ := crossing same pos R ha e
  obtain ⟨P,hP,cost⟩ := edge h1 h2
  have hi : insert c R ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem ha,?_⟩
    intro y hy
    rw [card_insert_of_notMem hc,Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp hy with rfl|hy
    · obtain ⟨D,hd,bd⟩ := reach b hb
      exact ⟨D+P,hd.append hP,by linarith only [bd,cost,lengthAdd D P]⟩
    obtain ⟨D,hd,bd⟩ := reach y hy
    exact ⟨D,hd,by linarith only [bd]⟩
  have bad := maximal _ hi
  rw [card_insert_of_notMem hc] at bad
  omega
end Mass.Repair
