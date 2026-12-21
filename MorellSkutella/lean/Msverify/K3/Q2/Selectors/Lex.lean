/-
The unique CAP-M1 carrier minimizing doubled mid arcs has empty red fiber.
It also uniquely minimizes red-box distance. The full
literal instance has a Q2 witness with two doubled mid arcs.
-/
import Msverify.K3.Q2.Selectors.Results

namespace Msverify.K3.Q2.Selectors.Lex

open Crossing FixedCarrier

abbrev Vertex := Fin 9
abbrev Arc := Fin 12

def edges : List (Vertex × Vertex) :=
  [(0,1),(0,7),(1,2),(1,4),(1,5),(2,3),(3,4),(3,8),(4,5),(5,6),(6,7),(7,8)]

private def prefixes : List (List (List Arc)) :=
  [[[]], [[0]], [[0,2]], [[0,2,5]], [[0,3],[0,2,5,6]],
   [[0,4],[0,3,8],[0,2,5,6,8]],
   [[0,4,9],[0,3,8,9],[0,2,5,6,8,9]],
   [[1],[0,4,9,10],[0,3,8,9,10],[0,2,5,6,8,9,10]],
   [[1,11],[0,4,9,10,11],[0,3,8,9,10,11],[0,2,5,7],[0,2,5,6,8,9,10,11]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![5,7,8]
  d := ![13,13,7]
  D := 91
  u := ![![91,0,42,49,0,42,42,0,91,0,0,0],
         ![56,35,21,7,28,21,21,0,28,56,56,0],
         ![91,0,39,52,0,39,0,39,52,52,52,52]]
  rules := ⟨[1,4,7,11], [2,3,5,6,9,10], [0,2,3,5,8,9,10],
    ![3,0,1,1,0,1,0,0,2,1,1,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11]
  tab v := prefixes.get v

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem sound : sample.Sound := by
  constructor
  · exact ⟨Fin.val, by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

theorem regime : sound.K.OpenRegime ∧ sound.K.m = 1 ∧ sound.K.q = 1 :=
  ⟨sound.openRegime, sound.m_one, sound.q_one⟩

def bad : Arc → ℤ := ![3,0,1,2,0,1,0,1,2,1,1,0]
def good : Arc → ℤ := ![3,0,2,1,0,2,1,1,2,1,1,0]

def inventory : Sample.Inventory Arc where
  vectors := [bad, ![3,0,1,1,1,1,1,0,2,2,2,1], ![3,0,1,2,0,1,1,0,3,2,2,1],
    good, ![3,0,2,1,0,2,2,0,3,2,2,1]]
  labelled := [[3,0,1,1,1,1,1,0,2,2,2,1], [3,0,1,2,0,1,1,0,3,2,2,1],
    [3,0,2,1,0,2,1,1,2,1,1,0], [3,0,2,1,0,2,2,0,3,2,2,1]]

theorem exact_inventory : sample.Complete inventory := by
  constructor <;> decide +kernel

theorem bad_cap : Cap sound.X bad :=
  (exact_inventory.mem_vectors sound bad).mp (by decide +kernel)

theorem bad_phi : phi sound.X bad = 1 := by
  rw [← sound.double_eq]
  decide +kernel

/-- Every other carrier costs at least two, including every labelable one. -/
theorem separation (N : Arc → ℤ) (h : Cap sound.X N) :
    N = bad ∨ 2 ≤ phi sound.X N := by
  have hcheck : ∀ M ∈ inventory.vectors, sample.key M = sample.key bad ∨
      2 ≤ sample.doubleCount M := by decide +kernel
  rw [← sound.double_eq]
  exact (hcheck N ((exact_inventory.mem_vectors sound N).mpr h)).imp_left (fun he => sound.key_inj he)

theorem optimal_iff (N : Arc → ℤ) :
    Optimal sound.X (fun M => (phi sound.X M : ℝ)) N ↔ N = bad := by
  constructor
  · intro h
    rcases separation N h.1 with he | he
    · exact he
    · have hn := h.2 bad bad_cap
      change (phi sound.X N : ℝ) ≤ phi sound.X bad at hn
      rw [bad_phi] at hn
      have h1 : phi sound.X N ≤ 1 := by exact_mod_cast hn
      omega
  · rintro rfl
    refine ⟨bad_cap, fun M hm => ?_⟩
    rcases separation M hm with rfl | he
    · exact le_rfl
    · change (phi sound.X bad : ℝ) ≤ phi sound.X M
      rw [bad_phi]
      exact_mod_cast (show 1 ≤ phi sound.X M by omega)

theorem lex_iff (N : Arc → ℤ) : LexOptimal sound.X N ↔ N = bad := by
  refine ⟨fun h => (optimal_iff N).mp h.1, ?_⟩
  rintro rfl
  refine ⟨(optimal_iff bad).mpr rfl, fun M hm he => ?_⟩
  rcases separation M hm with rfl | ht
  · exact le_rfl
  · rw [bad_phi] at he
    omega

theorem bad_cut : violates sound.X bad {4,5,6,7} := by
  unfold violates
  simp_rw [← sound.low_eq]
  change _ < ∑ v ∈ ({4,5,6,7} : Finset Vertex), endpointBalance sample.s (sample.t 2) 1 v
  decide +kernel

theorem unlabelable : ¬ Label sound.X bad := fun h =>
  bad_cap.label_iff_no_imbalance.mp h _ ((violates_iff _ _ _).mp bad_cut)

theorem empty_fiber : ¬ FractionallyLabelable sound.X bad :=
  fun h => unlabelable (bad_cap.label_iff_fractional.mpr h)

theorem no_good_minimum :
    ¬ ∃ N, Optimal sound.X (fun M => (phi sound.X M : ℝ)) N ∧ Label sound.X N := by
  rintro ⟨N, hn, hl⟩
  exact unlabelable ((optimal_iff N).mp hn ▸ hl)

theorem no_good_lex : ¬ ∃ N, LexOptimal sound.X N ∧ Label sound.X N :=
  fun ⟨N, hn, hl⟩ => no_good_minimum ⟨N, hn.1, hl⟩

theorem no_exchange :
    imbalance sound.X bad {4,5,6,7} ∧ ¬ ∃ M, Cap sound.X M ∧
      (phi sound.X M < phi sound.X bad ∨
       (phi sound.X M = phi sound.X bad ∧ omegaScore sound.X bad < omegaScore sound.X M)) := by
  refine ⟨(violates_iff _ _ _).mp bad_cut, ?_⟩
  rintro ⟨M, h, hi⟩
  rcases separation M h with rfl | ht
  · simp at hi
  · rw [bad_phi] at hi
    omega

theorem control : Cap sound.X good ∧ Label sound.X good ∧ phi sound.X good = 2 := by
  rw [← exact_inventory.mem_vectors sound, ← exact_inventory.mem_good sound,
    ← sound.double_eq]
  decide +kernel

theorem q2 : Witness sample ([0,3,8], [0,2,5,6,8,9,10], [0,2,5,7]) :=
  sound.witness _ (by decide +kernel) (by decide +kernel)

/-- Dropping the primary objective and minimizing distance to the red box
alone picks exactly the same vector, even with arbitrary favorable ties. -/
theorem red_iff (N : Arc → ℤ) :
    Optimal sound.X (redDistance sound.X) N ↔ N = bad := by
  have hcheck : ∀ M ∈ inventory.vectors, sample.key M = sample.key bad ∨
      sample.redNum bad < sample.redNum M := by decide +kernel
  have step (M : Arc → ℤ) (hm : Cap sound.X M) :
      M = bad ∨ redDistance sound.X bad < redDistance sound.X M := by
    rcases hcheck M ((exact_inventory.mem_vectors sound M).mpr hm) with he | he
    · exact Or.inl (sound.key_inj he)
    · right
      rw [← mul_lt_mul_iff_right₀ sound.Dpos, ← sound.red_eq, ← sound.red_eq]
      exact_mod_cast he
  constructor
  · intro h
    exact (step N h.1).resolve_right (not_lt.mpr (h.2 bad bad_cap))
  · rintro rfl
    refine ⟨bad_cap, fun M hm => ?_⟩
    rcases step M hm with rfl | he
    · exact le_rfl
    · exact he.le

theorem no_good_red :
    ¬ ∃ N, Optimal sound.X (redDistance sound.X) N ∧ Label sound.X N := by
  rintro ⟨N, hn, hl⟩
  exact unlabelable ((red_iff N).mp hn ▸ hl)

end Msverify.K3.Q2.Selectors.Lex
