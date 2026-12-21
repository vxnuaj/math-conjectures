/-
Two independent cut obstructions. A fixed normalized third flow may
give too little relief. Counting all but one positive entry can demand
more than the maximum path relief. Both instances still admit Q2 paths.
-/
import Msverify.K3.Q2.Controls.Checks
import Msverify.K3.Q2.Controls.Entries
import Msverify.K3.Q2.Controls.Third

namespace Msverify.K3.Q2.Controls

open Foundation JointFractional Crossing Selectors

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

noncomputable def realRelief (X : K3FractionalFlow tail head I) (z : A → ℝ)
    (S : Finset V) : ℝ :=
  (∑ a ∈ inCut tail head S, if 1 ≤ X.undiscountedLower a then z a else 0) -
    ∑ a ∈ thinExits X S, z a

omit [Fintype V] in
theorem realRelief_path (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (S : Finset V) :
    realRelief X (fun a => (P.flow a : ℝ)) S = (relief X P S : ℝ) := by
  classical
  unfold realRelief relief usableEntryCount thinPathExitCount thinExits thinPathExitIndicator
  rw [Finset.sum_filter, Int.cast_sub, Int.cast_sum, Int.cast_sum]
  simp

namespace Third

def cut : Finset Vertex := {1,2,3,4}

theorem crossing :
    inCut sample.tail sample.head cut = {0,1} ∧ outCut sample.tail sample.head cut = ∅ ∧
    sound.X.undiscountedLower 0 = 3 ∧ sound.X.undiscountedLower 1 = 0 ∧
    FiniteCap sound.X cut ∧ baselineDeficit sound.X cut = 1 := by
  rw [sound.lower_eq, finite_iff sound, deficit_eq sound]
  decide +kernel

theorem balance : (∑ v ∈ cut, lowerSupply sample.tail sample.head sound.K v) = -2 := by
  simp_rw [lower_eq_pair sound.q_one]
  change (∑ v ∈ cut, (endpointBalance sample.s (sample.t 0) 1 v +
    endpointBalance sample.s (sample.t 1) 1 v)) = -2
  decide +kernel

theorem obstruction :
    realRelief sound.X (sound.X.normalized 2) cut =
      14542952866471531766329 / 21553137385106566650953 ∧
    realRelief sound.X (sound.X.normalized 2) cut < (baselineDeficit sound.X cut : ℝ) := by
  have h0 : thinExits sound.X cut = ∅ := by rw [thin_eq sound]; decide +kernel
  obtain ⟨hin, _, h1, h2, _, hd⟩ := crossing
  rw [realRelief, hin, h0, Finset.sum_empty, sub_zero, Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton, h1, h2, hd, sound.normalized_eq,
    show sample.u 2 0 = 14542952866471531766329 by decide +kernel,
    show sample.D = 21553137385106566650953 by decide +kernel]
  norm_num

theorem q2 : Witness sample ([0], [0,2], [0,4]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 3 :=
  (routing_count sound).trans (by decide +kernel)

end Third

namespace Entries

def cut : Finset Vertex := {1,2,4,5}

def agg : Arc → ℤ := ![3660,1616,184,12,912,468,1356,260,1540,900]
def rnd : Arc → ℤ := ![2520,1437,138,9,684,468,1242,195,1380,900]
def ell : Arc → ℤ := ![228,0,0,0,0,0,0,0,0,0]

theorem reconstructed (a : Arc) :
    sound.X.aggregate a = (agg a : ℝ) / 456 ∧
    sound.X.roundedAggregate a = (rnd a : ℝ) / 456 ∧
    sound.X.lowerWindow a = (ell a : ℝ) / 456 := by
  have hrows : ∀ a, sample.original a = agg a ∧ 3 * sample.normalized a = rnd a ∧
      max (rnd a) (agg a - 912) = rnd a + ell a := by decide +kernel
  obtain ⟨hb, hx, hw⟩ := hrows a
  have he : sound.X.aggregate a = (agg a : ℝ) / 456 := by
    rw [sound.aggregate_eq, hb, show sample.D = 456 by decide +kernel]
    norm_num
  have hu : sound.X.roundedAggregate a = (rnd a : ℝ) / 456 := by
    rw [sound.rounded_eq, ← hx, show sample.d 2 = 3 by decide +kernel,
      show sample.D = 456 by decide +kernel]
    norm_num
  have hr : sound.K.rho1 = 2 := by
    rw [K3Instance.rho1, K3Instance.e1, sound.q_one, sound.e2_eq]
    change ((5 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((3 : ℤ) : ℝ) = 2
    norm_num
  have hh := sound.X.rounded_add_lower_eq_max_of_q_one sound.q_one a
  have hw' : max (rnd a : ℝ) ((agg a : ℝ) - 912) = (rnd a : ℝ) + ell a := by
    exact_mod_cast hw
  rw [he, hu, hr, show (agg a : ℝ) / 456 - 2 = ((agg a : ℝ) - 912) / 456 by ring,
    max_div_div_right (by norm_num : (0 : ℝ) ≤ 456), hw'] at hh
  exact ⟨he,hu,by linarith⟩

noncomputable def positiveEntries : ℤ :=
  ((inCut sample.tail sample.head cut).filter fun a => 1 ≤ sound.X.undiscountedLower a).card

theorem crossing :
    inCut sample.tail sample.head cut = {0,1,3,8} ∧
    outCut sample.tail sample.head cut = {6} ∧
    thinExits sound.X cut = {6} ∧ midExits sound.X cut = ∅ ∧
    positiveEntries = 3 ∧ FiniteCap sound.X cut ∧ baselineDeficit sound.X cut = 1 := by
  rw [positiveEntries, sound.lower_eq, thin_eq sound, mid_eq sound,
    finite_iff sound, deficit_eq sound]
  decide +kernel

/-- Full table, preserving the strict distinction between entering
via positive lower arcs and using thin exits. -/
theorem table :
    (sample.tab (sample.t 2)).map (fun l => (l, score sample cut l)) =
      [([0,5],1), ([3,9],0), ([0,4,9],1), ([1,7,9],1),
       ([2,8,9],1), ([1,6,8,9],1)] := by decide +kernel

theorem obstruction :
    (∀ P, relief sound.X P cut < positiveEntries - 1) ∧
    (∃ P, AllCuts sound.X P ∧ relief sound.X P cut = 1) := by
  obtain ⟨_,_,_,_,he,_,_⟩ := crossing
  constructor
  · intro P
    rw [he, score_eq sound]
    have h : ∀ l ∈ sample.tab (sample.t 2), score sample cut l < 3 - 1 := by decide +kernel
    exact h P.arcs (sound.table.complete P)
  · have h : [0,5] ∈ sample.tab (sample.t 2) := by decide +kernel
    obtain ⟨P, hp⟩ := sound.table.path (i := 2) h
    refine ⟨P, ?_, ?_⟩
    · rw [← red_iff sound, hp]
      decide +kernel
    · rw [score_eq sound, hp]
      decide +kernel

theorem q2 : Witness sample ([0], [1,6,8], [0,5]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem solutions :
    Nat.card {p // PathFeasible sample.tail sample.head sample.s sample.t
      sample.rules.T sample.rules.M sample.rules.lower p} = 3 :=
  (routing_count sound).trans (by decide +kernel)

end Entries

end Msverify.K3.Q2.Controls
