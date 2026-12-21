/-
Literal graph realizations of Q2-04x, Q2-05, Q2-06 and Q2-07.
The positive-support subgraph retains both the deficit-three obstruction
and failure of arbitrary shifted residual completion.
-/
import Msverify.K3.Q2.Controls.Checks
import Msverify.K3.Q2.Controls.Ferry
import Msverify.K3.Q2.Controls.PrunedTracks

namespace Msverify.K3.Q2.Controls

open Foundation JointFractional Crossing Selectors EntryCount
open DeficitBounds (ferryTail ferryHead ferryX1 ferryX2 ferryX3 ferryNlo ferryTarget
  ferryFatExitCut ferryNu ferryPi ferryP1 ferryP2 ferryTildeN deficit3Target)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Ferry

theorem matches_ferry :
    sample.tail = ferryTail ∧ sample.head = ferryHead ∧ sample.rules.lower = ferryNlo ∧
    ∀ a, ((sample.d 0 * sample.u 0 a : ℤ) : ℚ) / sample.D = ferryX1 a ∧
      ((sample.d 1 * sample.u 1 a : ℤ) : ℚ) / sample.D = ferryX2 a ∧
      ((sample.d 2 * sample.u 2 a : ℤ) : ℚ) / sample.D = ferryX3 a := by
  refine ⟨funext ?_, funext ?_, funext ?_, ?_⟩ <;> decide +kernel

theorem gate :
    sound.X.aggregate 0 = 39 / 2 ∧ sound.X.roundedAggregate 0 = 1945 / 144 ∧
    sound.X.lowerWindow 0 = 287 / 144 ∧ sound.X.undiscountedLower 0 = 3 := by
  have hh := sound.X.rounded_add_lower_eq_max_of_q_one sound.q_one 0
  have hr : sound.K.rho1 = 4 := by
    rw [K3Instance.rho1, K3Instance.e1, sound.q_one, sound.e2_eq]
    change ((9 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 4
    norm_num
  have ht : sound.X.aggregate 0 = 39 / 2 := by
    rw [sound.aggregate_eq, show sample.original 0 = 11232 by decide +kernel,
      show sample.D = 576 by decide +kernel]
    norm_num
  have hu : sound.X.roundedAggregate 0 = 1945 / 144 := by
    rw [sound.rounded_eq, show sample.normalized 0 = 1556 by decide +kernel,
      show sample.D = 576 by decide +kernel, show sample.d 2 = 5 by decide +kernel]
    norm_num
  rw [ht, hu, hr] at hh
  norm_num [max_def] at hh
  rw [sound.lower_eq]
  exact ⟨ht,hu,by linarith,by decide +kernel⟩

theorem fat :
    ¬ FiniteCap sound.X ferryFatExitCut ∧
    baselineDeficit sound.X ferryFatExitCut = 3 ∧
    ¬ baselineDeficit sound.X ferryFatExitCut ≤
      ((midExits sound.X ferryFatExitCut).card : ℤ) +
      (if sound.K.terminal 2 ∈ ferryFatExitCut then 1 else 0) -
      (if sound.K.source ∈ ferryFatExitCut then 1 else 0) := by
  rw [finite_iff sound, deficit_eq sound, mid_eq sound]
  change _ ∧ _ ∧ ¬ _ ≤ _ + (if sample.t 2 ∈ ferryFatExitCut then 1 else 0) -
    (if sample.s ∈ ferryFatExitCut then 1 else 0)
  decide +kernel

theorem two :
    FiniteCap sound.X ferryTarget ∧ baselineDeficit sound.X ferryTarget = 2 ∧
    (inCut sample.tail sample.head ferryTarget = {0,2,4,6}) ∧
    midExits sound.X ferryTarget = {1,3,5,7} ∧ thinExits sound.X ferryTarget = ∅ := by
  rw [finite_iff sound, deficit_eq sound, mid_eq sound, thin_eq sound]
  decide +kernel

def route : Triple Arc := ([8,0,1,16], [8,0,12,3,19], [8,0,1,2,3,4,5,6,15])

theorem q2 : Witness sample route :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

/-- The stored residual itself and the stored three paths pass the
graph-level constraints for the same literal instance. -/
theorem displayed :
    ∃ p : Routing sample.tail sample.head sample.s sample.t,
      encode p = route ∧ (p 0).flow = ferryP1 ∧ (p 1).flow = ferryP2 ∧
      (p 2).flow = ferryPi ∧ pathLoad p = ferryTildeN ∧
      CarrierPathFeasible sound.X (p 2) ferryTildeN ∧
      ResidualFeasible sound.X (p 2) ferryNu ∧ AllCuts sound.X (p 2) := by
  obtain ⟨p, hp, hg⟩ := q2
  have h1 : (p 0).flow = ferryP1 := by
    have h : (p 0).arcs = route.1 := congrArg Prod.fst hp
    funext a
    rw [← bit_eq, h]
    exact (show ∀ a, bit route.1 a = ferryP1 a by decide +kernel) a
  have h2 : (p 1).flow = ferryP2 := by
    have h : (p 1).arcs = route.2.1 := congrArg (fun l => l.2.1) hp
    funext a
    rw [← bit_eq, h]
    exact (show ∀ a, bit route.2.1 a = ferryP2 a by decide +kernel) a
  have h3 : (p 2).flow = ferryPi := by
    have h : (p 2).arcs = route.2.2 := congrArg (fun l => l.2.2) hp
    funext a
    rw [← bit_eq, h]
    exact (show ∀ a, bit route.2.2 a = ferryPi a by decide +kernel) a
  have he : pathLoad p = ferryTildeN := by
    rw [← Sample.load_encode, hp]
    exact funext (by decide +kernel)
  have hc := (sound.carrier_iff ferryTildeN (p 2)).mpr ⟨p, rfl, he, hg⟩
  have hn := carrierPath_to_residual _ _ _ hc
  have hsub : subtractPath sample.tail sample.head ferryTildeN (p 2) = ferryNu := by
    have hh : ferryTildeN = fun a => ferryNu a + (p 2).flow a := by rw [h3]; rfl
    rw [hh]
    exact subtract_added_path (I := sound.K) ferryNu (p 2)
  have hn : ResidualFeasible sound.X (p 2) ferryNu := by rw [← hsub]; exact hn
  exact ⟨p,hp,h1,h2,h3,he,hc,hn,
    (residual_exists_iff_all_finite_relief _ (sound.X.pathDecomposition _ _) _).mp ⟨_, hn⟩⟩

theorem red_paths : Nat.card {P // AllCuts sound.X P} = 3 :=
  (red_count sound).trans (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 40 :=
  (routing_count sound).trans (by decide +kernel)

end Ferry

open Selectors.Tracks in
theorem three :
    FiniteCap sound.X deficit3Target ∧ baselineDeficit sound.X deficit3Target = 3 ∧
    (inCut sample.tail sample.head deficit3Target = {0,9,18,21}) ∧
    midExits sound.X deficit3Target = {3,6,12,15} ∧ thinExits sound.X deficit3Target = ∅ := by
  rw [finite_iff sound, deficit_eq sound, mid_eq sound, thin_eq sound]
  decide +kernel

namespace PrunedTracks

def old : Arc → Tracks.Arc :=
  ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26]

theorem restriction :
    (∀ a, sample.tail a = Tracks.sample.tail (old a) ∧
      sample.head a = Tracks.sample.head (old a) ∧
      ∀ i, sample.u i a = Tracks.sample.u i (old a)) ∧
    (∀ a, (∃ b, old b = a) ↔ a ≠ 2 ∧ a ≠ 22) ∧
    (∀ a b, old a = old b → a = b) ∧
    sample.D = Tracks.sample.D ∧ sample.d = Tracks.sample.d ∧
    sample.s = Tracks.sample.s ∧ sample.t = Tracks.sample.t := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem three :
    FiniteCap sound.X deficit3Target ∧ baselineDeficit sound.X deficit3Target = 3 ∧
    (inCut sample.tail sample.head deficit3Target = {0,8,17,20}) ∧
    midExits sound.X deficit3Target = {2,5,11,14} ∧ thinExits sound.X deficit3Target = ∅ := by
  rw [finite_iff sound, deficit_eq sound, mid_eq sound, thin_eq sound]
  decide +kernel

def pair : Sample.Raw Arc :=
  ([0,3,5,8,12,15,19,21,22], [0,2,7,8,12,14,17,21,23])

theorem stuck :
    ShiftedResidualFeasible sound.X (Sample.vector pair) ∧
    ¬ Completes sound.X (Sample.vector pair) := by
  have hs : ShiftedResidualFeasible sound.X (Sample.vector pair) := by
    have hp : pair ∈ sample.pairs := by decide +kernel
    have hh : sample.shifted pair = true := by decide +kernel
    obtain ⟨p, h⟩ := sound.decode_pair hp
    rw [← h, Sample.vector_pack, ← sound.shifted_eq, h]
    exact hh
  rw [← sound.completion_eq _ hs]
  exact ⟨hs, by decide +kernel⟩

theorem q2 : Witness sample
    ([0,3,5,8,12,14,18,20,22], [0,2,7,8,11,16,17,21,23], [0,3,5,8,12,14,17,21,24]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

end PrunedTracks

end Msverify.K3.Q2.Controls
