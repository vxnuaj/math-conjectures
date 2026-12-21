/-
Three independent failures of conditioning the original decomposition on
a lower-three arc. The original literal rows are kept throughout.
-/
import Msverify.K3.Q2.Controls.Conditioning
import Msverify.K3.Q2.Controls.AnchorMid
import Msverify.K3.Q2.Controls.AnchorThin
import Msverify.K3.Q2.Controls.AnchorLower

namespace Msverify.K3.Q2.Controls

open JointFractional Crossing

namespace AnchorMid

def paths : Fin 3 → Mixture Arc :=
  ![[ (4,[0,4,7]), (81,[0,5]), (5,[1]) ],
    [(75,[0,4,8]), (5,[2])],
    [(45,[0,6]), (5,[3])]]

noncomputable def y := conditional paths 0

theorem exact_data : Standard sample 10 paths 0 := by
  constructor
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

theorem unit (i) : RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i) :=
  exact_data.unit sound i

theorem tested :
    sound.X.aggregate 4 = 79 / 10 ∧ sound.X.Mid 4 ∧ y 0 4 + y 1 4 = 89 / 85 := by
  rw [sound.aggregate_eq, sound.mid_eq,
    show sample.original 4 = 5688 by decide +kernel, show sample.D = 720 by decide +kernel]
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold Rules.M
    decide +kernel
  · change ((4 : ℤ) : ℝ) / ((85 : ℕ) : ℝ) + ((75 : ℤ) : ℝ) / ((75 : ℕ) : ℝ) = 89 / 85
    norm_num

theorem obstruction :
    ¬ Feasible sample.tail sample.head sample.s sample.t sound.X.Thin sound.X.Mid
      sound.X.undiscountedLower y := by
  intro h
  have hc := h.mid 4 tested.2.1
  rw [tested.2.2] at hc
  norm_num at hc

theorem q2 : Selectors.Witness sample ([0,5], [0,4,8], [0,6]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 1 :=
  (routing_count sound).trans (by decide +kernel)

end AnchorMid

namespace AnchorThin

def paths : Fin 3 → Mixture Arc :=
  ![[ (4,[0,4,7]), (81,[0,5]), (5,[1]) ],
    [(75,[0,6]), (5,[2])],
    [(45,[0,4,8]), (5,[3])]]

noncomputable def y := conditional paths 0

theorem exact_data : Standard sample 10 paths 0 := by
  constructor
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

theorem unit (i) : RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i) :=
  exact_data.unit sound i

theorem tested :
    sound.X.aggregate 4 = 49 / 10 ∧ sound.X.Thin 4 ∧ y 0 4 + y 1 4 + y 2 4 = 89 / 85 := by
  rw [sound.aggregate_eq, sound.thin_eq,
    show sample.original 4 = 3528 by decide +kernel, show sample.D = 720 by decide +kernel]
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold Rules.T
    decide +kernel
  · change ((4 : ℤ) : ℝ) / ((85 : ℕ) : ℝ) + ((0 : ℤ) : ℝ) / ((75 : ℕ) : ℝ) +
      ((45 : ℤ) : ℝ) / ((45 : ℕ) : ℝ) = 89 / 85
    norm_num

theorem obstruction :
    ¬ Feasible sample.tail sample.head sample.s sample.t sound.X.Thin sound.X.Mid
      sound.X.undiscountedLower y := by
  intro h
  have hc := h.thin 4 tested.2.1
  rw [tested.2.2] at hc
  norm_num at hc

theorem q2 : Selectors.Witness sample ([0,5], [0,6], [0,4,8]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 1 :=
  (routing_count sound).trans (by decide +kernel)

end AnchorThin

namespace AnchorLower

def paths : Fin 3 → Mixture Arc :=
  ![[(3349,[0,2,6,7]), (1751,[0,3]), (300,[1,6,7])],
    [(2955,[0,2,6,8]), (1545,[0,4]), (300,[1,6,8])],
    [(1773,[0,2,6,9]), (927,[0,5]), (300,[1,6,9])]]

noncomputable def y := conditional paths 0

theorem exact_data : Standard sample 600 paths 0 := by
  constructor
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

theorem unit (i) : RealSTFlow sample.tail sample.head sample.s (sample.t i) 1 (y i) :=
  exact_data.unit sound i

theorem tested :
    sound.X.aggregate 6 = 8977 / 600 ∧ sound.X.undiscountedLower 6 = 2 ∧
    sound.X.normalized 0 6 + sound.X.normalized 1 6 + sound.X.normalized 2 6 = 441691 / 216000 ∧
    (∀ i, y i 6 = 197 / 300) ∧ y 0 6 + y 1 6 + y 2 6 = 197 / 100 := by
  have hx (i) : y i 6 = 197 / 300 := by
    have h : ∀ i, 300 * mass (kept paths 0 i) 6 = 197 * (weight (kept paths 0 i) : ℤ) :=
      by decide +kernel
    have hm : (weight (kept paths 0 i) : ℝ) ≠ 0 := by exact_mod_cast (exact_data.positive i).ne'
    rw [y, conditional, scaled, div_eq_div_iff hm (by norm_num), mul_comm]
    exact_mod_cast h i
  refine ⟨?_,?_,?_,hx,by rw [hx,hx,hx]; norm_num⟩
  · rw [sound.aggregate_eq, show sample.original 6 = 3231720 by decide +kernel,
      show sample.D = 216000 by decide +kernel]
    norm_num
  · rw [sound.lower_eq]
    decide +kernel
  · simp_rw [sound.normalized_eq]
    rw [← add_div, ← add_div, ← Int.cast_add, ← Int.cast_add,
      show sample.u 0 6 + sample.u 1 6 + sample.u 2 6 = 441691 by decide +kernel,
      show sample.D = 216000 by decide +kernel]
    norm_num

theorem obstruction :
    (sound.X.undiscountedLower 6 : ℝ) <
      sound.X.normalized 0 6 + sound.X.normalized 1 6 + sound.X.normalized 2 6 ∧
    ¬ Feasible sample.tail sample.head sample.s sample.t sound.X.Thin sound.X.Mid
      sound.X.undiscountedLower y := by
  obtain ⟨_,hl,hn,_,hy⟩ := tested
  refine ⟨by rw [hl,hn]; norm_num, fun hf => ?_⟩
  have hh := hf.lower 6
  rw [hl,hy] at hh
  norm_num at hh

theorem q2 : Selectors.Witness sample ([0,3], [0,2,6,8], [0,2,6,9]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 4 :=
  (routing_count sound).trans (by decide +kernel)

end AnchorLower

end Msverify.K3.Q2.Controls
