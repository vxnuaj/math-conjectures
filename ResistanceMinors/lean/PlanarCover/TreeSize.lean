module
public import PlanarCover.Poisson
/-! The connected lower bound on volume. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

def internal (G : V → Finset V) (S : Finset V) := ∑ x ∈ S, (G x ∩ S).card

omit [Fintype V] in
lemma add_vertex (sc : SimpleConnected G) {S : Finset V} {u v : V}
    (hu : u ∈ S) (e : v ∈ G u) (hv : v ∉ S) :
    internal G S + 2 ≤ internal G (insert v S) := by
  have lt (x) (_ : x ∈ S) : (G x ∩ S).card ≤ (G x ∩ insert v S).card :=
    card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _))
  have gap : (G u ∩ S).card < (G u ∩ insert v S).card := by
    apply card_lt_card
    refine ⟨inter_subset_inter (Subset.refl _) (subset_insert _ _),?_⟩
    intro sub
    exact hv (mem_inter.mp (sub (mem_inter.mpr ⟨e,mem_insert_self _ _⟩))).2
  have a := sum_lt_sum lt ⟨u,hu,gap⟩
  have b : 0 < (G v ∩ insert v S).card :=
    card_pos.mpr ⟨u,mem_inter.mpr ⟨(sc.2.1 _ _).mp e,mem_insert_of_mem hu⟩⟩
  unfold internal
  rw [sum_insert hv]
  omega

lemma tree_size (sc : SimpleConnected G) (x : V) :
    2*Fintype.card V ≤ internal G univ + 2 := by
  let F := (univ : Finset V).powerset.filter fun S => 2*S.card ≤ internal G S + 2
  have hx : {x} ∈ F := by simp [F]
  obtain ⟨S,hs,m⟩ := exists_max_image F card ⟨_,hx⟩
  have a := (mem_filter.mp hs).2
  have b := m _ hx
  rw [card_singleton] at b
  obtain ⟨u,hu⟩ := card_pos.mp b
  have step (i j) (e : j ∈ G i) (h : i ∈ S) : j ∈ S := by
    by_contra t
    have v := add_vertex sc h e t
    have w := card_insert_of_notMem t
    have mem : insert j S ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by omega⟩
    have := m _ mem
    omega
  have all : S = univ := eq_univ_of_forall (propagate sc (P := fun z => z ∈ S) hu step)
  rwa [all,card_univ] at a

omit [DecidableEq V] in
theorem vol_min (sc : SimpleConnected G) (x : V) : 2*((Fintype.card V : ℝ)-1) ≤ vol G := by
  classical
  have b : (2:ℝ)*Fintype.card V ≤ (internal G univ:ℝ) + 2 := by exact_mod_cast tree_size sc x
  simp [internal] at b
  unfold vol
  linarith

end Cover.Law
