import Covering.Tiles

/-! Sum the vertex slicing inequality separately on every sufficiently
large component of a row. -/
open Finset Classical
noncomputable section
namespace Cube.Tiles
variable {n q R k s : ℕ} [NeZero R] {x y : Word n q} {D : Finset (Fin n)}
    {S : Finset (Word n R)}

def usable (R k : ℕ) (D : Finset (Fin n)) (x : Word n q) :=
  (face D x).filter fun y => k ≤ (free R D y).card

def family (q : ℕ) (z : Word n R) (S : Finset (Word n R)) :=
  Alphabet.take (fun x : Word n q => residue R ∘ x) S z

lemma single (hs : vertexHits S k s) (z : Word n R) (hk : k ≤ (free R D x).card) :
    s * (tile R D x).card ≤ R^k * (family q z S ∩ tile R D x).card := by
  have hc : (tile R D x).card ≤ R^(free R D x).card := by
    rw [← faceCard _ (project z x)]
    exact card_le_card_of_injOn (project z) (fun _ => projects z) (unique_on ..)
  have hh := Cube.slice (NeZero.pos R) S hk hs _ rfl (project z x)
  have he : (S ∩ face (free R D x) (project z x)).card ≤
      (family q z S ∩ tile R D x).card := by
    apply card_le_card_of_surjOn (project z)
    intro a ha
    obtain ⟨hS,hA⟩ := mem_inter.mp ha
    obtain ⟨y,hy,he⟩ := exists_on hA
    exact ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show project z y ∈ S by rwa [he]⟩,hy⟩,he⟩
  apply (Nat.mul_le_mul_left s hc).trans
  apply le_trans _ (Nat.mul_le_mul_left (R^k) (hh.trans he))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk,mul_comm]

omit [NeZero R] in
lemma same_face (hy : y ∈ face D x) : face D x = face D y := by
  ext u
  rw [onFace,onFace]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [onFace.mp hy i hi]

omit [NeZero R] in
lemma component (hy : y ∈ usable R k D x) :
    ((usable R k D x).filter fun u => code R u = code R y) = tile R D y := by
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  ext u
  simp only [usable,tile,mem_filter,same_face hy]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rwa [free_eq D h.2]⟩,h.2⟩⟩

theorem summed (hs : vertexHits S k s) (z : Word n R) (D : Finset (Fin n)) (x : Word n q) :
    s * (usable R k D x).card ≤ R^k * (family q z S ∩ face D x).card := by
  let U := usable R k D x
  let A := family q z S
  let K := U.image (code R)
  have hU : Set.MapsTo (code R) (↑U : Set (Word n q)) ↑K :=
    fun _ h => mem_image_of_mem _ h
  have hA : Set.MapsTo (code R) (↑(A ∩ U) : Set (Word n q)) ↑K :=
    fun _ h => hU (mem_inter.mp h).2
  apply le_trans _ (Nat.mul_le_mul_left (R^k) (card_le_card (show A ∩ U ⊆ A ∩ face D x from
    inter_subset_inter Subset.rfl (filter_subset ..))))
  rw [card_eq_sum_card_fiberwise hU,card_eq_sum_card_fiberwise hA,mul_sum,mul_sum]
  apply sum_le_sum
  intro c hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  have hh : ((A ∩ U).filter fun u => code R u = code R y) =
      A ∩ U.filter (fun u => code R u = code R y) := by
    ext u
    simp [and_assoc]
  rw [hh,component hy]
  exact single hs z (mem_filter.mp hy).2

end Cube.Tiles
