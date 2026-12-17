import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Choose

namespace Burning
open SimpleGraph

def CanFinish {V : Type*} (G : SimpleGraph V) (W B : ℕ) : Prop :=
  ∃ source : Fin B → V, ∀ v : V, ∃ i : Fin B, ∃ p : G.Walk (source i) v,
    W * p.length ≤ B - (i.val + 1)

lemma CanFinish.mono {V : Type*} [Nonempty V] {G : SimpleGraph V} {W B C : ℕ}
    (h : CanFinish G W B) (hle : B ≤ C) : CanFinish G W C := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun i => if hi : i.val < B then x ⟨i.val,hi⟩ else Classical.arbitrary V, fun v => ?_⟩
  obtain ⟨i,p,hp⟩ := hx v
  refine ⟨⟨i.val,by omega⟩, ?_⟩
  dsimp only
  rw [dif_pos i.isLt]
  exact ⟨p, by omega⟩

abbrev V (h : ℕ) := Fin (20*h)

/-- Every non-root vertex has exactly one edge down to a smaller label. -/
def parent (h x : ℕ) : ℕ :=
  if x < 4*h then x-1 else if x % 2 = 0 then (x-4*h)/4 else x-1

def family (h : ℕ) : SimpleGraph (V h) :=
  fromRel (fun x y => parent h x.val = y.val)

instance (h : ℕ) : DecidableRel (family h).Adj := by
  unfold family
  infer_instance

variable {h : ℕ}

lemma up {x y : V h} (hlt : x.val < y.val) (he : parent h y.val = x.val) :
    (family h).Adj x y :=
  (fromRel_adj _ _ _).mpr ⟨ne_of_lt (show x < y from hlt), Or.inr he⟩

theorem connected (hh : 0 < h) : (family h).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, ?_⟩
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases hv : v.val = 0
    · have : v = ⟨0, by omega⟩ := Fin.ext hv
      rw [this]
    have lt : parent h v.val < v.val := by unfold parent; split_ifs <;> omega
    let u : V h := ⟨parent h v.val, lt.trans v.isLt⟩
    exact (ih u lt).trans (up lt rfl).reachable

theorem tree (hh : 0 < h) : (family h).IsTree := by
  have hc := connected hh
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let z : V h := ⟨0, by omega⟩
  let edge (v : V h) : Sym2 (V h) :=
    s(v, ⟨parent h v.val, by unfold parent; split_ifs <;> omega⟩)
  have sub : (family h).edgeFinset ⊆ (Finset.univ.erase z).image edge := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, family, fromRel_adj] at he
      rcases he with ⟨hne, ha|ha⟩
      · refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hz
          subst x
          simp [z,parent,show 0 < 4*h by omega] at ha
          exact hne (Fin.ext ha)
        · exact congrArg (fun w => s(x,w)) (Fin.ext ha)
      · refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hz
          subst y
          simp [z,parent,show 0 < 4*h by omega] at ha
          exact hne (Fin.ext ha.symm)
        · rw [Sym2.eq_swap]
          exact congrArg (fun w => s(y,w)) (Fin.ext ha)
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at bound
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_fin]
  omega

end Burning
