import Covering.GraphEndpoint
import Covering.ComplementCut

/-! The endpoint in terms of finite complete-host optimum ratios. -/
noncomputable section
open Finset Classical Filter Topology
namespace Covers.Partite
open Lower Product
variable {W V E J : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype J] {G : E → Finset W} {H : J → Finset V}
    {r s t d : ℕ}

theorem endpoint_limit (hr : 0 < r) (hi : Function.Injective G)
    (hG : ∀ i, (G i).card = r) (ht : t ≤ Fintype.card E) :
    Tendsto (ratio (univ.image G) r t) atTop (𝓝 1) ↔ Fintype.card E < t+best G r := by
  have h : ∀ a ∈ univ.image G, a.card = r := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hG i
  have he := density_limit (univ.image G) r t h
    (by rwa [card_image_of_injective _ hi,card_univ])
  rw [← endpoint hr hi hG ht]
  exact ⟨fun hl => tendsto_nhds_unique he hl,fun e => e ▸ he⟩

theorem graph_join_limit (hs : 0 < s) (hi : Function.Injective G) (hj : Function.Injective H)
    (hG : ∀ i, (G i).card = 2) (hH : ∀ j, (H j).card = s)
    (ht : t ≤ Fintype.card E * Fintype.card J) :
    Tendsto (ratio (univ.image (join G H)) (2+s) t) atTop (𝓝 1) ↔
      Fintype.card E * Fintype.card J < t + best G 2 * best H s := by
  rw [endpoint_limit (by omega) (join_inj hi hj) (sizes hG hH)
    (by rwa [Fintype.card_prod]),graph_product hs hG hH,Fintype.card_prod]

theorem graph_power_limit (hi : Function.Injective G) (hG : ∀ i, (G i).card = 2)
    (hd : 0 < d) (ht : t ≤ Fintype.card E^d) :
    Tendsto (ratio (family (factors G d)) (d*2) t) atTop (𝓝 1) ↔
      Fintype.card E^d < t + (best G 2)^d := by
  have he : Function.Injective (tag (factors G d)) :=
    fun _ _ h => tag_inj _ (fun _ => hi) (congrArg Finset.val h)
  have hu : uniform (factors G d) (d*2) := by
    simpa using uniform_sum (factors G d) (fun _ => 2) (fun _ i => hG i)
  have hh : Fintype.card (Fin d → E) = Fintype.card E^d := by simp
  rw [family,endpoint_limit (by omega) he hu (hh.symm ▸ ht),graph_power hG hd,hh]

end Covers.Partite
