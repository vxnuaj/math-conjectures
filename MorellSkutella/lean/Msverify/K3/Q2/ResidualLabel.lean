/- Fixed shifted residual. A fractional completion, a path and a cut test
give the same selection problem. -/
import Msverify.K3.Q2.Selectors.Residual
import Msverify.ExternalInputs.ExternalInputs
import Msverify.Foundations.Certificates

namespace Msverify.K3.Q2.ResidualLabel
open EntryCount Foundation Selectors ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (n : A → ℤ)

noncomputable def must (a : A) : ℤ := if n a < X.undiscountedLower a then 1 else 0
noncomputable def can (a : A) : ℤ := by
  classical
  exact if X.Thin a ∧ n a = 1 then 0 else 1

def CutTest := HoffmanCutCondition tail head (must X n) (can X n)
  (endpointBalance I.source (I.terminal 2) 1)

def RealCompletion := ∃ f, RealBoxFlow tail head (must X n) (can X n)
  (endpointBalance I.source (I.terminal 2) 1) f

theorem bounds (a : A) : 0 ≤ must X n a ∧ must X n a ≤ can X n a := by
  by_cases h : X.Thin a ∧ n a = 1
  · simp [must,can,h,X.windows.thin_lower_zero a h.1]
  · rw [can,if_neg h,must]
    split <;> decide

omit [Fintype V] in
theorem completion_iff_path (hn : ShiftedResidualFeasible X n)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    CarrierPathFeasible X P (fun a => n a + P.flow a) ↔
    ∀ a, must X n a ≤ P.flow a ∧ P.flow a ≤ can X n a := by
  rw [path_iff X n hn]
  constructor
  · rintro ⟨hf,hb⟩ a
    have h₀ := P.flow_nonneg a
    have h₁ := P.flow_le_one a
    have h₂ := hf a
    have h₃ := hb a
    constructor
    · unfold must
      split <;> omega
    · unfold can
      split
      · next h => exact le_of_eq (h₃ h.1 h.2)
      · exact h₁
  · intro h
    constructor
    · intro a ha
      have hh := (h a).1
      rw [must,if_pos ha] at hh
      exact le_antisymm (P.flow_le_one a) hh
    · intro a ha he
      have hh := (h a).2
      rw [can,if_pos ⟨ha,he⟩] at hh
      exact le_antisymm hh (P.flow_nonneg a)

theorem completion_iff_cut (hn : ShiftedResidualFeasible X n) :
    Completes X n ↔ CutTest X n := by
  have hs : ∑ v, endpointBalance I.source (I.terminal 2) 1 v = 0 := by
    simpa using sum_endpointBalance I.source (I.terminal 2) 1 Finset.univ
  unfold CutTest
  rw [← boundedTransshipment_iff_cutCondition tail head (bounds X n) hs]
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨P.flow,(completion_iff_path X n hn P).mp hP,P.div_flow⟩
  · rintro ⟨z,hz,hd⟩
    obtain ⟨P,hP⟩ := exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 2) I.dag z (fun a => (bounds X n a).1.trans (hz a).1) hd
    refine ⟨P,(completion_iff_path X n hn P).mpr fun a => ?_⟩
    rw [← hP]
    exact hz a

theorem completion_iff_real (hn : ShiftedResidualFeasible X n) :
    Completes X n ↔ RealCompletion X n := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨fun a => (P.flow a : ℝ),fun a => ?_,fun v => ?_⟩
    · change (must X n a : ℝ) ≤ (P.flow a : ℝ) ∧ (P.flow a : ℝ) ≤ (can X n a : ℝ)
      exact_mod_cast (completion_iff_path X n hn P).mp hP a
    · rw [div_intCast,P.div_flow]
  · rintro ⟨f,hf,hd⟩
    apply (completion_iff_cut X n hn).mpr
    intro S
    have h := crossing_identity tail head f S
    simp_rw [hd] at h
    have hi := Finset.sum_le_sum (s := inCut tail head S) (fun a _ => (hf a).1)
    have ho := Finset.sum_le_sum (s := outCut tail head S) (fun a _ => (hf a).2)
    exact_mod_cast h.trans_le (sub_le_sub ho hi)

theorem shifted_of_path {P : DirectedPath tail head I.source (I.terminal 2)}
    (h : CarrierPathFeasible X P n) :
    ShiftedResidualFeasible X (subtractPath tail head n P) := by
  apply (shifted_iff X _).mpr
  refine ⟨fun a => ?_,fun a ha => ?_,fun a ha => ?_,fun v => ?_⟩
  · have := h.lower a
    have := h.path_le a
    have := P.flow_le_one a
    unfold subtractPath
    omega
  · have := h.thin_cap a ha
    have := P.flow_nonneg a
    unfold subtractPath
    omega
  · have := h.mid_path_cap a ha
    unfold subtractPath
    omega
  · rw [div_subtractPath,h.divergence,absorbedSupply_sub_third]

theorem selection_iff :
    (∃ P N, CarrierPathFeasible X P N) ↔
    ∃ ν, ShiftedResidualFeasible X ν ∧ CutTest X ν := by
  constructor
  · rintro ⟨P,N,h⟩
    have hn := shifted_of_path X N h
    refine ⟨_,hn,(completion_iff_cut X _ hn).mp ⟨P,?_⟩⟩
    simpa [subtractPath] using h
  · rintro ⟨ν,hn,h⟩
    obtain ⟨P,hP⟩ := (completion_iff_cut X _ hn).mpr h
    exact ⟨P,_,hP⟩

end Msverify.K3.Q2.ResidualLabel
