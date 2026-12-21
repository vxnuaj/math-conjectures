module
public import PlanarCover.Net
/-! Starting triangle. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] {x y : V}

def link (x y u : V) := if u = x then ({y} : Finset V) else if u = y then {x} else ∅

lemma link_mem (ne : x ≠ y) (u v : V) :
    v ∈ link x y u ↔ u = x ∧ v = y ∨ u = y ∧ v = x := by
  unfold link
  split_ifs <;> simp only [mem_singleton,notMem_empty] <;> grind

def seed (ne : x ≠ y) : Net V where
  live := {x,y}
  G := link x y
  level := fun _ => 1
  simple := fun u => by rw [link_mem ne]; grind
  sym := fun u v => by rw [link_mem ne,link_mem ne]; tauto
  present := fun u v e => by
    rw [link_mem ne] at e
    simp only [mem_insert,mem_singleton]
    tauto
  lip := fun _ _ _ => by decide
  connected := by
    intro c eq u v hu hv
    have xy := eq x y (by simp) (by simp) ((link_mem ne _ _).mpr (.inl ⟨rfl,rfl⟩))
    simp only [mem_insert,mem_singleton] at hu hv
    grind

lemma seed_safe (ne : x ≠ y) : Safe (seed ne).G [(x,y),(x,y)] := by
  refine ⟨?_,?_⟩
  · intro e he
    simp at he
    subst e
    exact (link_mem ne _ _).mpr (.inl ⟨rfl,rfl⟩)
  intro A B T _ _ _ _ d t
  have emp : T = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    obtain ⟨_,_,⟨a,ha,e⟩,⟨b,hb,f⟩⟩ := t u hu
    have neq : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
    have ea := (link_mem ne _ _).mp e
    have eb := (link_mem ne _ _).mp f
    grind
  rw [emp,card_empty,load,load,load]
  unfold fee
  split <;> decide

variable [Fintype V]
lemma start (size : 3 ≤ Fintype.card V) :
    ∃ (d : Net V) (a x y : V), d.live.card = 3 ∧ a ∈ d.live ∧
      d.level a = 0 ∧ d.level x = 1 ∧ d.level y = 1 ∧ Safe d.G [(x,y)] ∧
      ∀ f : V → ℚ, 2*(f x-f a)^2 + 2*(f y-f a)^2 ≤ E d.G f := by
  obtain ⟨x,_⟩ := room (S := (∅ : Finset V)) (by simp; omega)
  obtain ⟨y,hy⟩ := room (S := ({x} : Finset V)) (by simp; omega)
  have ne : x ≠ y := by simpa [ne_comm] using hy
  have c : (seed ne).live.card = 2 := by simp [seed,ne]
  obtain ⟨d,a,t,ma,la,s,ef⟩ := add_tip (seed_safe ne) (by omega)
    0 le_rfl (Nat.zero_le _) le_rfl (Nat.zero_le _)
  refine ⟨d,a,x,y,by rw [t.count,c],ma,la,t.fix _ (by simp [seed]),t.fix _ (by simp [seed]),
    s.tail.tail,?_⟩
  intro f
  linarith only [ef f,nn (seed ne).G f]

end Cover.Voltage.Strip
