import Covering.SmallMulti
import Covering.FlatLimit

/-! Exact minima for all feasible ranks at demands one through four. -/
open Finset
noncomputable section
namespace Polar
variable {d t k : ℕ}

lemma at_min {S : Finset (V d)} (hs : Cover S t) (hc : S.card = k)
    (hl : ∀ T : Finset (V d), Cover T t → k ≤ T.card) : m d t = k := by
  obtain ⟨⟨T,ht,he⟩,hm⟩ := optimal (H := fun S => Cover S t) hs
  exact le_antisymm (hm.trans hc.le) ((hl T ht).trans he.le)

theorem m_one (d : ℕ) : m d 1 = 2^d := by
  obtain ⟨_,ht,hc,_⟩ := exact_one d
  exact at_min ht hc (fun _ => one_lower)

theorem m_two (d : ℕ) : m (d+1) 2 = 3*2^d := by
  obtain ⟨_,ht,hc⟩ := dyadic (show 1 ≤ d+1 by omega)
  rw [pow_one] at ht hc
  rw [pow_succ] at hc
  exact at_min ht (by omega) (fun _ => (two _ _).as_set)

lemma rank_two : Cover ((points 2).erase 0) 3 ∧ ((points 2).erase 0).card = 9 := by
  refine ⟨⟨erase_subset ..,fun A h => ?_⟩,?_⟩
  · have he : (points 2).erase 0 ∩ A = A.erase 0 := by
      ext x
      rw [mem_inter,mem_erase,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hx,ha⟩ => ⟨⟨hx,h.singular ha⟩,ha⟩⟩
    rw [he]
    by_cases hz : 0 ∈ A
    · rw [card_erase_of_mem hz,h.card]; decide
    rw [erase_eq_of_notMem hz,h.card]
    decide
  rw [card_erase_of_mem in_points]
  have hh := size 2
  norm_num at hh
  omega

theorem m_three (d : ℕ) : m (d+2) 3 = 9*2^d := by
  obtain ⟨_,ht,hc⟩ := expand rank_two.1 (show 2 ≤ d+2 by omega)
  rw [rank_two.2,pow_add] at hc
  exact at_min ht (by omega) (fun _ => (three _ _).as_set)

theorem m_four (d : ℕ) : m (d+2) 4 = 10*2^d := by
  obtain ⟨_,ht,hc⟩ := dyadic (show 2 ≤ d+2 by omega)
  rw [pow_add] at hc
  exact at_min ht (by omega) (fun _ => (four _ _).as_set)

end Polar
