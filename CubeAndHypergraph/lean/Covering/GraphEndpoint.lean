import Covering.EndpointBelow
import Covering.Triangle

/-! An exact threshold for the graph powers from the covering problem. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Product
variable {W V E J : Type} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    {G : E → Finset W} {H : J → Finset V} {r t d : ℕ}

lemma transport (u : W ≃ V) (e : E ≃ J)
    (he : ∀ i, (G i).val.map u = (H (e i)).val) (r : ℕ) : best G r = best H r := by
  have h (f : V → Fin r) : units G (f ∘ u) = units H f := by
    rw [units,units,card_filter,card_filter]
    apply Fintype.sum_equiv e
    intro i
    simp only [← Multiset.map_map,he]
  apply le_antisymm
  · apply best_le
    intro g
    have l : (g ∘ u.symm) ∘ u = g := by ext; simp
    rw [← l,h]
    exact bound _ _
  apply best_le
  intro f
  rw [← h]
  exact bound _ _

def cutFirst (W : Type) (d : ℕ) : (Fin (d+1) × W) ≃ W ⊕ (Fin d × W) :=
  Equiv.ofBijective (first d) ⟨(first d).injective,by
    rintro (a|⟨i,b⟩)
    · exact ⟨(0,a),rfl⟩
    exact ⟨(i.succ,b),rfl⟩⟩

lemma cut_split (G : E → Finset W) (d r : ℕ) :
    best (tag (factors G (d+1))) r = best (join G (tag (factors G d))) r := by
  apply transport (cutFirst _ _) (Fin.consEquiv (fun _ => E)).symm
  intro t
  change (tag (factors G (d+1)) t).val.map (first d) =
    Lower.combine (G (t 0)).val (tag (factors G d) (fun i => t i.succ)).val
  rw [tag_map,lab,Fin.sum_univ_succ,Lower.combine,tag_map,lab]
  congr 1

lemma cut_single (G : E → Finset W) (r : ℕ) :
    best (tag (factors G 1)) r = best G r := by
  apply transport (Equiv.uniqueProd _ _) (Equiv.funUnique _ _)
  intro t
  rw [tag_map,lab,Fin.sum_univ_one]
  exact Multiset.map_id _

theorem graph_power (hG : ∀ i, (G i).card = 2) (hd : 0 < d) :
    best (tag (factors G d)) (d*2) = (best G 2)^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d; simpa using cut_single G 2
    have hi : uniform (factors G d) (d*2) := by
      simpa using uniform_sum (factors G d) (fun _ => 2) (fun _ i => hG i)
    rw [cut_split,show (d+1)*2 = 2+d*2 by omega,
      graph_product (by omega) hG hi,ih (by omega),pow_succ']

variable [DecidableEq W]

theorem graph_endpoint (hi : Function.Injective G) (hG : ∀ i, (G i).card = 2)
    (hd : 0 < d) (ht : t ≤ Fintype.card E^d) :
    delta (factors G d) (d*2) t = 1 ↔ Fintype.card E^d < t + (best G 2)^d := by
  have he : Function.Injective (tag (factors G d)) :=
    fun _ _ h => tag_inj _ (fun _ => hi) (congrArg Finset.val h)
  have hu : uniform (factors G d) (d*2) := by
    simpa using uniform_sum (factors G d) (fun _ => 2) (fun _ i => hG i)
  have hh : Fintype.card (Fin d → E) = Fintype.card E^d := by simp
  rw [delta,family,endpoint (by omega) he hu (hh.symm ▸ ht),graph_power hG hd,hh]

lemma triangle_best : best Triangle.G 2 = 2 := by
  apply le_antisymm
  · apply best_le
    decide +kernel
  apply le_trans _ (bound Triangle.G (![0,1,1] : Fin 3 → Fin 2))
  decide +kernel

theorem triangle_endpoint (hd : 0 < d) (ht : t ≤ 3^d) :
    delta (factors Triangle.G d) (d*2) t = 1 ↔ 3^d < t + 2^d := by
  rw [graph_endpoint Triangle.simple.1 Triangle.simple.2 hd (by simpa using ht),
    Fintype.card_fin,triangle_best]

end Covers.Partite
