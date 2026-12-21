import Covering.Frames
import Covering.CellDensity

/-! A cover on smaller rows supplies the same relative demand on every
larger row, even when the stars may move. -/
noncomputable section
open Finset Classical
namespace Cube
variable {I : Type} [Fintype I] [DecidableEq I]
  {q l d k s t n : ℕ} [NeZero q] {p : ℝ}

omit [NeZero q] in
lemma cut_meet {S : Finset (Cell I q)} (hm : meet S k l s) (D : Finset I)
    {e : Fin d ↪ I} (he : ∀ i, i ∈ D ↔ ∃ j, e j = i)
    (x : I → Fin q) : meet ((S ∩ row D x l).image (cut e)) k l s := by
  intro A hA y
  let z := Function.extend e y x
  have hs : row (A.map e) z l ⊆ row D x l := by
    intro P hp
    refine mem_row.mpr ⟨(mem_row.mp hp).1,?_⟩
    intro i hi
    have hn := mt (he i).mpr hi
    have ht : i ∉ A.map e := fun h => by
      obtain ⟨j,_,hj⟩ := mem_map.mp h
      exact hn ⟨j,hj⟩
    rw [(mem_row.mp hp).2 i ht]
    simp only [z,Function.extend,dif_neg hn]
  have hr := hm (A.map e) (by rw [card_map,hA]) z
  apply hr.trans
  apply card_le_card_of_injOn (cut e)
  · intro P hp
    obtain ⟨hP,hp⟩ := mem_inter.mp hp
    have hz := hs hp
    refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mpr ⟨hP,hz⟩),mem_row.mpr
      ⟨by rw [← card_map (f := e),cut_stars he hz,(mem_row.mp hz).1],?_⟩⟩
    intro j hj
    have hn : e j ∉ A.map e := fun h => hj ((mem_map' e).mp h)
    rw [cut,(mem_row.mp hp).2 _ hn]
    unfold z
    rw [e.injective.extend_apply]
  exact (cut_inj he x l).mono (fun _ h => hs (mem_inter.mp h).2)

lemma meet.larger {S : Finset (Cell I q)} (hm : meet S k l s)
    (hl : l ≤ k) (hk : k ≤ d) (ht : t*number q k l ≤ s*number q d l) :
    meet S d l t := by
  intro D hd x
  obtain ⟨e,he⟩ := enumerate hd
  let T := (S ∩ row D x l).image (cut e)
  have hT : T ⊆ layer (Fin d) q l := by
    rw [← cut_image hd he x]
    exact image_mono _ inter_subset_right
  have hf := counting 0 (byStars T) hk hl (valid_byStars _)
    ((byStars_hits ..).mpr (cut_meet hm D he x))
  rw [byStars_total _ _ hT,show T = (S ∩ row D x l).image (cut e) by rfl,
    card_image_of_injOn ((cut_inj he x l).mono inter_subset_right)] at hf
  exact Nat.le_of_mul_le_mul_right (ht.trans hf) (number_pos hl)

theorem affordable.larger (h : affordable I q k l s p) (hl : l ≤ k) (hk : k ≤ d)
    (ht : t*number q k l ≤ s*number q d l) :
    affordable I q d l t p := by
  obtain ⟨S,hs,hm,hc⟩ := h
  exact ⟨S,hs,hm.larger hl hk ht,hc⟩

end Cube
