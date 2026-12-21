module
public import PlanarCover.ResistanceFacts
/-! The introductory examples. The bags along a path have size three.
The complete graph shows why a single interface can cost quadratically
many edges, even when both sets have at most k vertices. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Sum

def bags {t : ℕ} (i : Fin t) : Finset (Poles t) := {inl true,inl false,inr i}

theorem pole_decomposition {t : ℕ} (ht : 0 < t) :
    (∀ i : Fin t, (bags i).card = 3) ∧
    (∀ x : Poles t, ∃ i, x ∈ bags i) ∧
    (∀ x y : Poles t, y ∈ bip t x → ∃ i, x ∈ bags i ∧ y ∈ bags i) ∧
    (∀ x : Poles t, ∀ i j k, i ≤ j → j ≤ k → x ∈ bags i → x ∈ bags k → x ∈ bags j) := by
  refine ⟨fun i => by simp [bags],?_,?_,?_⟩
  · rintro (x|x)
    · exact ⟨⟨0,ht⟩,by cases x <;> simp [bags]⟩
    exact ⟨x,by simp [bags]⟩
  · rintro (x|x) (y|y) a
    · simp [bip,Links.nb] at a
    · exact ⟨y,by cases x <;> simp [bags]⟩
    · exact ⟨x,by cases y <;> simp [bags]⟩
    · simp [bip,Links.nb] at a
  · rintro (x|x) i j k a b u v
    · cases x <;> simp [bags]
    simp only [bags,mem_insert,mem_singleton,inr.injEq,reduceCtorEq,false_or] at u v ⊢
    exact le_antisymm (u ▸ a) (v ▸ b)

theorem triangle_pair :
    SimpleConnected tri ∧ Excludes tri 2 ∧ distance tri 0 1 = 1 ∧
      resistance tri 0 1 = 2/3 ∧ (distance tri 0 1:ℝ)/resistance tri 0 1 = 3/2 := by
  have ne : (0:Fin 3) ≠ 1 := by decide
  have a : distance tri 0 1 ≤ 1 :=
    (Slabs.within tri_sc).mp (absorb tri 0 (center tri 1 0)
      (show (0:Fin 3) ∈ tri 1 by decide))
  have d := a.antisymm (distance_pos tri_sc ne)
  have i := lower_capacity (G := tri) (K := 3) ne tri_lower
  have j := Bands.complete_bound (G := tri) ne
  norm_num at i j
  have c : capacity tri 0 1 = 3/2 := by linarith only [i,j]
  refine ⟨tri_sc,tri_ex,d,?_⟩
  norm_num [resistance,c,d]

namespace Split
abbrev W (a b : ℕ) := Fin a ⊕ Fin b

def clique (a b : ℕ) (x : W a b) := univ.erase x
def left (a b : ℕ) : Finset (W a b) := univ.image inl
def right (a b : ℕ) : Finset (W a b) := univ.image inr

variable {a b k : ℕ}

lemma connected (S : W a b → Prop) : Joined (clique a b) S := by
  intro c h x y u v
  by_cases p : y = x
  · rw [p]
  exact h x y u v (by simp [clique,p])

lemma simple (a b : ℕ) : SimpleConnected (clique a b) :=
  ⟨by simp [clique],by simp [clique,eq_comm],connected _⟩

theorem full_drop (f : W a b → ℚ)
    (s : ∀ x ∈ left a b, f x = 1) (t : ∀ x ∈ right a b, f x = 0) :
    E (clique a b) f = 2 * (a:ℚ) * b := by
  have l (i : Fin a) := s (inl i) (by simp [left])
  have r (i : Fin b) := t (inr i) (by simp [right])
  simp [E,clique,sum_erase_eq_sub,Fintype.sum_sum_type,l,r]
  ring

theorem balanced (hk : 2 ≤ k) :
    let a := (k+2)/2
    let b := (k+3)/2
    a+b = k+2 ∧ Excludes (clique a b) (k+1) ∧
    conn (clique a b) (left a b) ∧ conn (clique a b) (right a b) ∧
    Disjoint (left a b) (right a b) ∧ left a b ∪ right a b = univ ∧
    (left a b).card = a ∧ (right a b).card = b ∧
    k ≤ 2*a ∧ k ≤ 2*b ∧ a ≤ k ∧ b ≤ k := by
  dsimp
  refine ⟨by omega,excludes_of_thin (simple _ _).2.1 (Bands.small ?_),
    connected _,connected _,?_,?_,?_,?_,by omega,by omega,by omega,by omega⟩
  · simp [W]; omega
  · simp [disjoint_left,left,right]
  · ext (x|x) <;> simp [left,right]
  · simp [left,card_image_of_injective _ inl_injective]
  · simp [right,card_image_of_injective _ inr_injective]

end Split
end Cover.Voltage
end
