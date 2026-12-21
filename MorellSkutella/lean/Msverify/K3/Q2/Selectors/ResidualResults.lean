/-
Completing an arbitrary shifted residual can fail. Minimizing the
number of forced arcs still permits bad ties. The positive controls
show that neither example contradicts Q2.
-/
import Msverify.K3.Q2.Selectors.Results
import Msverify.K3.Q2.Selectors.ResidualCensus
import Msverify.K3.Q2.Selectors.Tracks
import Msverify.K3.Q2.Selectors.Tie

namespace Msverify.K3.Q2.Selectors

open Crossing EntryCount Sample JointFractional FixedCarrier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A}

theorem Witness.satisfies {l : Triple A} (hw : Witness G l) (h : G.Sound) :
    ∃ N, Cap h.X N ∧ Label h.X N := by
  obtain ⟨p, _, hp⟩ := hw
  have hh := (h.carrier_iff (pathLoad p) (p 2)).mpr ⟨p, rfl, rfl, hp⟩
  refine ⟨pathLoad p, ⟨⟨pathLoad p, hh.nonneg, hh.lower, hh.thin_cap, ?_, hh.divergence⟩,
    rfl⟩, p 2, hh⟩
  exact fun a ha => (hh.mid_path_cap a ha).trans
    ((add_le_add (le_refl (1 : ℤ)) ((p 2).flow_le_one a)).trans_eq (by norm_num))

omit [Fintype V] in
theorem Report.lex_exists {tail head : A → V} {I : K3Instance tail head}
    {X : K3FractionalFlow tail head I} {v : ℝ} {n g b : ℕ}
    (hr : Report X (fun N => (phi X N : ℝ)) v n g b) :
    ∃ N, LexOptimal X N := by
  let Q := {N // Optimal X (fun M => (phi X M : ℝ)) N}
  haveI : Finite Q := hr.finite
  letI := Fintype.ofFinite Q
  obtain ⟨N,hN,hv⟩ := hr.attained
  let x : Q := ⟨N, (hr.optimal_iff N).mpr ⟨hN,hv⟩⟩
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image (Finset.univ : Finset Q)
    (fun z => omegaScore X z.val) ⟨x, Finset.mem_univ _⟩
  refine ⟨y.val, y.property, fun M hm he => ?_⟩
  have hM := (hr.optimal_iff M).mpr ⟨hm, by
    rw [he]
    exact ((hr.optimal_iff _).mp y.property).2⟩
  exact hy ⟨M,hM⟩ (Finset.mem_univ _)

namespace Doubled

theorem bad_cut : violates sound.X bad {3, 4, 5} := by
  unfold violates
  simp_rw [← sound.low_eq]
  change _ < ∑ v ∈ ({3, 4, 5} : Finset Vertex), endpointBalance sample.s (sample.t 2) 1 v
  decide +kernel

end Doubled

theorem Doubled.lex : ∃ N, LexOptimal Doubled.sound.X N ∧ Label Doubled.sound.X N := by
  obtain ⟨N, h⟩ := Doubled.phi_report.lex_exists
  exact ⟨N, h, Doubled.lex_labels N h⟩

namespace Distance

theorem bad_cut : violates sound.X bad {1, 2, 4, 5} := by
  unfold violates
  simp_rw [← sound.low_eq]
  change _ < ∑ v ∈ ({1, 2, 4, 5} : Finset Vertex), endpointBalance sample.s (sample.t 2) 1 v
  decide +kernel

end Distance

theorem Distance.lex : ∃ N, LexOptimal Distance.sound.X N ∧ Label Distance.sound.X N := by
  obtain ⟨N, h⟩ := Distance.phi_report.lex_exists
  exact ⟨N, h, Distance.lex_labels N h⟩

theorem Nearest.lex : ∃ N, LexOptimal Nearest.sound.X N ∧ Label Nearest.sound.X N := by
  obtain ⟨N, h⟩ := Nearest.phi_report.lex_exists
  exact ⟨N, h, Nearest.lex_labels N h⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Tie

def residuals : Sample.ResidualList Arc where
  accepted :=
   [([1],[0,2]),
    ([1],[1,4])]
  loads :=
   [![1,1,1,0,0],
    ![0,2,0,0,1]]

theorem exact_residuals : sample.Exact residuals := by
  constructor <;> decide +kernel

theorem census : sample.ResidualReport sound 2 2 1 1 2 1 1 1 1 :=
  exact_residuals.report sound (by constructor <;> decide +kernel)

def bad : Sample.Raw Arc := ([1], [0,2])
def good : Sample.Raw Arc := ([1], [1,4])

theorem minimum (ν : Arc → ℤ) (h : ShiftedResidualFeasible sound.X ν) :
    forcedCount sound.X ν = 1 ∧ MinForced sound.X ν := by
  have h1 (μ : Arc → ℤ) (hμ : ShiftedResidualFeasible sound.X μ) :
      forcedCount sound.X μ = 1 := by
    obtain ⟨hy, hn⟩ := census.profile μ hμ
    exact Classical.byCases hy hn
  exact ⟨h1 ν h, h, fun μ hμ => (h1 ν h).trans_le (h1 μ hμ).ge⟩

theorem obstruction :
    MinForced sound.X (vector bad) ∧ ¬ Completes sound.X (vector bad) ∧
    sample.forced (vector bad) = [1] ∧ sample.blocked (vector bad) = [2] := by
  have hs := (exact_residuals.witness sound bad (by decide +kernel)).2
  rw [← sound.completion_eq _ hs]
  exact ⟨(minimum _ hs).2, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem control :
    MinForced sound.X (vector good) ∧ Completes sound.X (vector good) ∧
    sample.forced (vector good) = [0] ∧ sample.blocked (vector good) = [] := by
  have hs := (exact_residuals.witness sound good (by decide +kernel)).2
  rw [← sound.completion_eq _ hs]
  exact ⟨(minimum _ hs).2, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem q2 : Witness sample ([1], [1,4], [0,3]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem totals : ∀ a, sound.X.aggregate a =
    ((![7,17,1,6,7] a : ℤ) : ℝ) / 2 := by
  intro a
  rw [sound.aggregate_eq, show sample.D = 8 by decide +kernel]
  have he : ∀ a, sample.original a = 4 * ![7,17,1,6,7] a := by decide +kernel
  rw [he]
  push_cast
  ring

end Tie

namespace Tracks

def residuals : Sample.ResidualList Arc where
  accepted :=
   [([0,4,6,9,13,15,19,21,24],[0,3,8,9,12,17,18,23,25]),
    ([0,3,8,9,13,15,19,21,24],[0,4,6,9,12,17,18,23,25]),
    ([0,4,6,9,12,17,19,21,24],[0,3,8,9,13,15,18,23,25]),
    ([0,3,8,9,12,17,19,21,24],[0,4,6,9,13,15,18,23,25]),
    ([0,4,6,9,13,15,18,23,24],[0,3,8,9,12,17,19,21,25]),
    ([0,4,6,9,13,15,18,23,24],[0,3,8,9,12,17,18,23,25]),
    ([0,4,6,9,13,15,18,23,24],[0,3,8,9,13,16,20,23,25]),
    ([0,3,8,9,13,15,18,23,24],[0,4,6,9,12,17,19,21,25]),
    ([0,3,8,9,13,15,18,23,24],[0,4,6,9,12,17,18,23,25]),
    ([0,3,8,9,13,15,18,23,24],[0,4,6,9,13,16,20,23,25]),
    ([0,4,6,9,12,17,18,23,24],[0,3,8,9,13,15,19,21,25]),
    ([0,4,6,9,12,17,18,23,24],[0,3,8,9,13,15,18,23,25]),
    ([0,4,6,9,12,17,18,23,24],[0,3,8,9,13,16,20,23,25]),
    ([0,3,8,9,12,17,18,23,24],[0,4,6,9,13,15,19,21,25]),
    ([0,3,8,9,12,17,18,23,24],[0,4,6,9,13,15,18,23,25]),
    ([0,3,8,9,12,17,18,23,24],[0,4,6,9,13,16,20,23,25]),
    ([0,4,6,9,13,16,20,23,24],[0,3,8,9,13,15,18,23,25]),
    ([0,4,6,9,13,16,20,23,24],[0,3,8,9,12,17,18,23,25]),
    ([0,3,8,9,13,16,20,23,24],[0,4,6,9,13,15,18,23,25]),
    ([0,3,8,9,13,16,20,23,24],[0,4,6,9,12,17,18,23,25])]
  loads :=
   [![2,0,0,1,1,0,1,0,1,2,0,0,1,1,0,1,0,1,1,1,0,1,0,1,1,1,0],
    ![2,0,0,1,1,0,1,0,1,2,0,0,1,1,0,1,0,1,2,0,0,0,0,2,1,1,0],
    ![2,0,0,1,1,0,1,0,1,2,0,0,0,2,0,1,1,0,1,0,1,0,0,2,1,1,0],
    ![2,0,0,1,1,0,1,0,1,2,0,0,1,1,0,0,1,1,1,0,1,0,0,2,1,1,0]]

theorem exact_residuals : sample.Exact residuals := by
  constructor <;> decide +kernel

theorem census : sample.ResidualReport sound 676 20 12 8 4 2 2 4 6 :=
  exact_residuals.report sound (by constructor <;> decide +kernel)

def bad : Sample.Raw Arc :=
  ([0,4,6,9,13,16,20,23,24], [0,3,8,9,13,15,18,23,25])

theorem obstruction :
    ShiftedResidualFeasible sound.X (vector bad) ∧ ¬ Completes sound.X (vector bad) ∧
    sample.forced (vector bad) = [0,9,17,18,19,21] ∧
    sample.blocked (vector bad) = [16,20] := by
  have hs := (exact_residuals.witness sound bad (by decide +kernel)).2
  rw [← sound.completion_eq _ hs]
  exact ⟨hs, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem branch :
    sample.tail 18 = sample.tail 19 ∧ sample.head 18 ≠ sample.head 19 ∧
    ∀ P : DirectedPath sample.tail sample.head sample.s (sample.t 2),
      ¬ (P.flow 18 = 1 ∧ P.flow 19 = 1) := by
  have h : ∀ l ∈ sample.tab (sample.t 2), ¬ (bit l 18 = 1 ∧ bit l 19 = 1) := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun P => ?_⟩
  simpa only [bit_eq] using h P.arcs (sound.table.complete P)

theorem q2 : Witness sample
    ([0,4,6,9,13,15,19,21,24], [0,3,8,9,12,17,18,23,25], [0,4,6,9,13,15,18,23,26]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

theorem support : ∀ a, 0 < sound.X.aggregate a ↔ a ≠ 2 ∧ a ≠ 22 := by
  intro a
  rw [sound.aggregate_eq, lt_div_iff₀ sound.Dpos, zero_mul]
  exact_mod_cast (show ∀ a, 0 < sample.original a ↔ a ≠ 2 ∧ a ≠ 22 by decide +kernel) a

end Tracks

end Msverify.K3.Q2.Selectors
