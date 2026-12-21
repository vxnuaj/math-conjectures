/-
Support, global ceiling and frozen-marginal obstructions in literal Q2.
-/
import Msverify.K3.Q2.Controls.Transport
import Msverify.K3.Q2.Controls.Bridge
import Msverify.K3.Q2.Controls.PrunedBridge
import Msverify.K3.Q2.Controls.Frozen

namespace Msverify.K3.Q2.Controls

open JointFractional Crossing Selectors

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Frozen

theorem gate :
    sound.X.aggregate 0 = 99 / 5 ∧ sound.X.roundedAggregate 0 = 27 / 2 ∧
    sound.X.lowerWindow 0 = 23 / 10 ∧ sound.X.undiscountedLower 0 = 3 := by
  have hh := sound.X.rounded_add_lower_eq_max_of_q_one sound.q_one 0
  have hr : sound.K.rho1 = 4 := by
    rw [K3Instance.rho1, K3Instance.e1, sound.q_one, sound.e2_eq]
    change ((9 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 4
    norm_num
  have ht : sound.X.aggregate 0 = 99 / 5 := by
    rw [sound.aggregate_eq, show sample.original 0 = 198 by decide +kernel,
      show sample.D = 10 by decide +kernel]
    norm_num
  have hu : sound.X.roundedAggregate 0 = 27 / 2 := by
    rw [sound.rounded_eq, show sample.normalized 0 = 27 by decide +kernel,
      show sample.D = 10 by decide +kernel, show sample.d 2 = 5 by decide +kernel]
    norm_num
  rw [ht, hu, hr] at hh
  norm_num [max_def] at hh
  rw [sound.lower_eq]
  exact ⟨ht,hu,by linarith,by decide +kernel⟩

theorem original (i : Fin 3) : sound.X.normalized i 0 = 9 / 10 := by
  rw [sound.normalized_eq, (show ∀ i, sample.u i 0 = 9 by decide +kernel) i,
    show sample.D = 10 by decide +kernel]
  norm_num

/-- A stronger failure even for real unit flows satisfying only lower rows. -/
theorem movement (y : Fin 3 → Arc → ℝ)
    (hu : ∀ i, RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i))
    (hl : ∀ a, (sound.X.undiscountedLower a : ℝ) ≤ y 0 a + y 1 a + y 2 a) :
    ∀ i, y i 0 = 1 ∧ y i ≠ sound.X.normalized i := by
  rw [sound.lower_eq] at hl
  intro i
  have h1 := force sound 0 (by decide +kernel) hu hl i
  refine ⟨h1, fun he => ?_⟩
  rw [he, original] at h1
  norm_num at h1

def route : Triple Arc := ([0,2], [0,4], [0,6])

theorem q2 : Witness sample route :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 1 :=
  (routing_count sound).trans (by decide +kernel)

end Frozen

namespace Bridge

theorem bridge : Connector sample 2 3 10 := by
  unfold Connector
  decide +kernel

theorem value :
    sound.X.roundedAggregate 10 = 14 ∧ sound.X.normalized 2 10 = 0 ∧
    sound.X.undiscountedLower 10 = 2 := by
  rw [sound.normalized_eq, sound.rounded_eq, sound.lower_eq,
    show sample.u 2 10 = 0 by decide +kernel, show sample.normalized 10 = 924 by decide +kernel,
    show sample.D = 462 by decide +kernel, show sample.d 2 = 7 by decide +kernel]
  refine ⟨by norm_num, by simp, by decide +kernel⟩

theorem movement (y : Fin 3 → Arc → ℝ)
    (hu : ∀ i, RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i))
    (hl : ∀ a, (sound.X.undiscountedLower a : ℝ) ≤ y 0 a + y 1 a + y 2 a) :
    ∀ i, y i 10 = 1 := by
  rw [sound.lower_eq] at hl
  exact bridge.all sound hu hl

theorem no_box : ¬ ∃ N, BoxG sound.X N :=
  bridge.no_box sound (by decide +kernel)

theorem no_supported_red :
    ¬ ∃ P : DirectedPath sample.tail sample.head sample.s (sample.t 2),
      AllCuts sound.X P ∧ ∀ e, P.flow e = 1 → 0 < sound.X.commodity 2 e :=
  bridge.no_supported_red sound (by decide +kernel)

theorem q2 : Witness sample
    ([7,0,19,2,10,3,11,4,12,5,13], [7,0,19,2,10,3,16,5,17], [7,0,19,2,10,3,16,5,21]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 4 :=
  (routing_count sound).trans (by decide +kernel)

end Bridge

namespace PrunedBridge

def old : Arc → Bridge.Arc :=
  ![0,1,2,3,4,5,7,8,9,10,11,12,13,15,16,17,19,20,21]

theorem restriction :
    (∀ a, sample.tail a = Bridge.sample.tail (old a) ∧
      sample.head a = Bridge.sample.head (old a) ∧
      ∀ i, sample.u i a = Bridge.sample.u i (old a)) ∧
    (∀ a, (∃ b, old b = a) ↔ 0 < Bridge.sample.original a) ∧
    (∀ a b, old a = old b → a = b) ∧
    sample.D = Bridge.sample.D ∧ sample.d = Bridge.sample.d ∧
    sample.s = Bridge.sample.s ∧ sample.t = Bridge.sample.t := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem bridge : Connector sample 2 3 9 := by
  unfold Connector
  decide +kernel

theorem value :
    sound.X.roundedAggregate 9 = 14 ∧ sound.X.normalized 2 9 = 0 ∧
    sound.X.undiscountedLower 9 = 2 := by
  rw [sound.normalized_eq, sound.rounded_eq, sound.lower_eq,
    show sample.u 2 9 = 0 by decide +kernel, show sample.normalized 9 = 924 by decide +kernel,
    show sample.D = 462 by decide +kernel, show sample.d 2 = 7 by decide +kernel]
  refine ⟨by norm_num, by simp, by decide +kernel⟩

theorem movement (y : Fin 3 → Arc → ℝ)
    (hu : ∀ i, RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i))
    (hl : ∀ a, (sound.X.undiscountedLower a : ℝ) ≤ y 0 a + y 1 a + y 2 a) :
    ∀ i, y i 9 = 1 := by
  rw [sound.lower_eq] at hl
  exact bridge.all sound hu hl

theorem no_box : ¬ ∃ N, BoxG sound.X N :=
  bridge.no_box sound (by decide +kernel)

theorem no_supported_red :
    ¬ ∃ P : DirectedPath sample.tail sample.head sample.s (sample.t 2),
      AllCuts sound.X P ∧ ∀ e, P.flow e = 1 → 0 < sound.X.commodity 2 e :=
  bridge.no_supported_red sound (by decide +kernel)

theorem q2 : Witness sample
    ([6,0,16,2,9,3,10,4,11,5,12], [6,0,16,2,9,3,14,5,15], [6,0,16,2,9,3,14,5,18]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 4 :=
  (routing_count sound).trans (by decide +kernel)

end PrunedBridge

end Msverify.K3.Q2.Controls
