module
public import PlanarCover.Wiring
@[expose] public section
namespace Cover.Voltage
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

theorem five_layers (sc : SimpleConnected G) (ex : Excludes G 3) :
    PerLayer G 2 (2*5) := by
  intro A B F H ca cb nb dis fr hr fk hk
  have i : Side G A (F ∩ A) := ⟨ca,fun x hx y e n z =>
    mem_inter.mpr ⟨fr x hx y e n z,hx⟩,inter_subset_right,(card_le_card inter_subset_left).trans fk⟩
  have j : Side G B (H ∩ B) := ⟨cb,fun x hx y e n z =>
    mem_inter.mpr ⟨hr x hx y e n z,hx⟩,inter_subset_right,(card_le_card inter_subset_left).trans hk⟩
  norm_num
  exact wired_five sc ex i j nb dis

/-- Unit edge resistance. Every positive distance lower bound d gives
a unit drop of undirected energy at most 5/d. -/
theorem five (sc : SimpleConnected G) (ex : Excludes G 3) : Ratio G 5 :=
  by_layers G sc (thin_of_excludes sc.2.1 ex) (by decide) (five_layers sc ex)

theorem compares_five (sc : SimpleConnected G) (ex : Excludes G 3) : Compares G 5 := by
  simpa only [Compares,Ratio,Nat.cast_ofNat] using five sc ex

end Cover.Voltage
