/-
Three positive-support obstructions to selecting a carrier. Minima and
tie counts range over every integral CAP-M1 vector.
-/
import Msverify.K3.Q2.Selectors.Scores
import Msverify.K3.Q2.Selectors.DoubledInventory
import Msverify.K3.Q2.Selectors.DistanceInventory
import Msverify.K3.Q2.Selectors.NearestInventory

namespace Msverify.K3.Q2.Selectors

open Crossing JointFractional FixedCarrier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A}

/-- The indicated triple itself satisfies the unrestricted Q2 path rows. -/
def Witness (G : Sample V A) (l : Triple A) :=
  ∃ p : Routing G.tail G.head G.s G.t, encode p = l ∧
    PathFeasible G.tail G.head G.s G.t G.rules.T G.rules.M G.rules.lower p

omit [Fintype V] in
theorem Sample.Sound.witness (h : G.Sound) (l : Triple A)
    (hm : l ∈ routes G.tab G.t) (hg : (G.rules.test l).good = true) : Witness G l := by
  obtain ⟨p, rfl⟩ := h.table.decode hm
  exact ⟨p, rfl, (Rules.good_iff (r := G.rules) h.covers p).mp hg⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Doubled

theorem phi_report : Report sound.X (fun N => (phi sound.X N : ℝ)) 1 7 6 1 := by
  have hc : sample.Checked inventory sample.doubleCount 1 7 6 1 := by
    constructor <;> decide +kernel
  simpa using hc.report exact_inventory sound (cost := fun N => (phi sound.X N : ℝ))
    (D := 1) (by norm_num) (fun N => by simp [sound.double_eq])

def bad : Arc → ℤ := ![3,0,0,0,1,2,0,0,0,1,2,0,0,1,0]

theorem obstruction :
    Optimal sound.X (fun N => (phi sound.X N : ℝ)) bad ∧ ¬Label sound.X bad ∧
      (∀ a, sound.X.Mid a ∧ bad a = 2 ↔ a = 5) := by
  rw [phi_report.optimal_iff, ← sound.mem_caps, exact_inventory.cap,
    ← exact_inventory.mem_good sound, sound.mid_eq]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩
  · rw [← sound.double_eq]
    exact_mod_cast (show sample.doubleCount bad = 1 by decide +kernel)
  · unfold Rules.M
    decide +kernel

theorem q2 : Witness sample ([0,6], [0,5,10,13], [0,4,7,10,13,14]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem lex_labels (N : Arc → ℤ) (h : LexOptimal sound.X N) : Label sound.X N := by
  have el : ∀ K ∈ inventory.vectors, sample.key K ∉ inventory.labelled →
      ∃ M ∈ inventory.vectors, sample.doubleCount M = sample.doubleCount K ∧
        sample.overlapNum K < sample.overlapNum M := by decide +kernel
  by_contra hn
  obtain ⟨M, hm, he, hs⟩ := el N ((exact_inventory.mem_vectors sound _).mpr h.1.1)
    (fun e => hn ((exact_inventory.mem_good sound _).mp e))
  rw [sound.double_eq, sound.double_eq] at he
  have ht := h.2 M ((exact_inventory.mem_vectors sound _).mp hm) he
  have hu := mul_le_mul_of_nonneg_left ht sound.Dpos.le
  rw [← sound.overlap_eq, ← sound.overlap_eq] at hu
  exact hs.not_ge (by exact_mod_cast hu)

end Doubled

namespace Distance

theorem phi_report : Report sound.X (fun N => (phi sound.X N : ℝ)) 0 20 20 0 := by
  have hc : sample.Checked inventory sample.doubleCount 0 20 20 0 := by
    constructor <;> decide +kernel
  simpa using hc.report exact_inventory sound (cost := fun N => (phi sound.X N : ℝ))
    (D := 1) (by norm_num) (fun N => by simp [sound.double_eq])

theorem red_report : Report sound.X (redDistance sound.X) 1 20 18 2 := by
  have hc : sample.Checked inventory sample.redNum 1296 20 18 2 := by
    constructor <;> decide +kernel
  have hr := hc.report exact_inventory sound (cost := (redDistance sound.X)) sound.Dpos sound.red_eq
  change Report _ _ (((1296 : ℤ) : ℝ) / ((1296 : ℤ) : ℝ)) _ _ _ at hr
  norm_num at hr ⊢
  exact hr

def bad : Arc → ℤ := ![2,0,0,1,1,0,0,1,0,1,0,0,0,0]

theorem obstruction :
    Optimal sound.X (redDistance sound.X) bad ∧ ¬Label sound.X bad ∧
      (∀ a, sound.X.Mid a ∧ bad a = 2 ↔ a = 0) := by
  rw [red_report.optimal_iff, ← sound.mem_caps, exact_inventory.cap,
    ← exact_inventory.mem_good sound, sound.mid_eq]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩
  · have he := sound.red_eq bad
    rw [show sample.redNum bad = 1296 by decide +kernel,
      show sample.D = 1296 by decide +kernel] at he
    norm_num at he
    linarith only [he]
  · unfold Rules.M
    decide +kernel

theorem q2 : Witness sample ([1,9], [2], [0,7,13]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem decomposition : ∃ p : Routing sample.tail sample.head sample.s sample.t,
    encode p = ([0,4,9], [0,7], [3]) ∧ pathLoad p = bad := by
  let l : Triple Arc := ([0,4,9], [0,7], [3])
  have hl : l ∈ routes sample.tab sample.t := by decide +kernel
  have hb : ∀ a, Sample.load l a = bad a := by decide +kernel
  obtain ⟨p, hp⟩ := sound.table.decode hl
  exact ⟨p, hp, by rw [← Sample.load_encode, hp]; exact funext hb⟩

/-- Conversion to the score with constant removed used in the archived example. -/
theorem offset (N : Arc → ℤ) (h : Optimal sound.X (redDistance sound.X) N) :
    (sample.d 2 : ℝ) * (redDistance sound.X N - ∑ a, sound.X.normalized 2 a) = -20 / 3 := by
  have hs : ∑ a, sample.u 2 a = 3024 := by decide +kernel
  rw [(red_report.optimal_iff N |>.mp h).2]
  simp_rw [sound.normalized_eq]
  rw [← Finset.sum_div, ← Int.cast_sum, hs,
    show sample.D = 1296 by decide +kernel, show sample.d 2 = 5 by decide +kernel]
  norm_num

theorem lex_labels (N : Arc → ℤ) (h : LexOptimal sound.X N) : Label sound.X N :=
  phi_report.every_labels N h.1

end Distance

namespace Nearest

theorem phi_report : Report sound.X (fun N => (phi sound.X N : ℝ)) 0 27 27 0 := by
  have hc : sample.Checked inventory sample.doubleCount 0 27 27 0 := by
    constructor <;> decide +kernel
  simpa using hc.report exact_inventory sound (cost := fun N => (phi sound.X N : ℝ))
    (D := 1) (by norm_num) (fun N => by simp [sound.double_eq])

theorem total_report : Report sound.X (aggregateDistance sound.X) (49817 / 10764) 1 0 1 := by
  have hc : sample.Checked inventory sample.totalNum 49817 1 0 1 := by
    constructor <;> decide +kernel
  have hr := hc.report exact_inventory sound (cost := (aggregateDistance sound.X)) sound.Dpos sound.total_eq
  change Report _ _ (((49817 : ℤ) : ℝ) / ((10764 : ℤ) : ℝ)) _ _ _ at hr
  norm_num at hr ⊢
  exact hr

def bad : Arc → ℤ := ![3,0,0,0,0,0,2,0,0,1,0,2,0,0,0,0,0,1,0,0]

theorem obstruction :
    Optimal sound.X (aggregateDistance sound.X) bad ∧ ¬Label sound.X bad ∧
      (∀ a, sound.X.Mid a ∧ bad a = 2 ↔ a = 11) := by
  rw [total_report.optimal_iff, ← sound.mem_caps, exact_inventory.cap,
    ← exact_inventory.mem_good sound, sound.mid_eq]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩
  · have he := sound.total_eq bad
    rw [show sample.totalNum bad = 49817 by decide +kernel,
      show sample.D = 10764 by decide +kernel] at he
    norm_num at he
    linarith only [he]
  · unfold Rules.M
    decide +kernel

theorem q2 : Witness sample ([0,7], [0,8], [0,6,11,18]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem bad_cut : violates sound.X bad {4, 5} := by
  unfold violates
  simp_rw [← sound.low_eq]
  change _ < ∑ v ∈ ({4, 5} : Finset Vertex), endpointBalance sample.s (sample.t 2) 1 v
  decide +kernel

theorem no_good_nearest :
    ¬ ∃ N, Optimal sound.X (aggregateDistance sound.X) N ∧ Label sound.X N :=
  total_report.none_labels

theorem lex_labels (N : Arc → ℤ) (h : LexOptimal sound.X N) : Label sound.X N :=
  phi_report.every_labels N h.1

end Nearest

end Msverify.K3.Q2.Selectors
