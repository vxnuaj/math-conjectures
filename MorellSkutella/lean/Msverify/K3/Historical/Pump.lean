/- The budget in the ordered pump estimate is a load bound.
   In PC1 the designated mid arc has cap one but is not thin. -/
import Msverify.Foundations.Intervals
import Msverify.K3.Core.PC1Preliminary
import Msverify.K3.Q1.S2XGraph

namespace Msverify.Intervals

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)

noncomputable def budget (wide : ℝ) (a : A) : ℝ := by
  classical
  exact if X.Thin a then I.c else wide

theorem s2x_budget (hm : I.m = 1) (a : A) (ha : s2xUpper X a ≠ none) :
    X.aggregate a < budget X (2 * I.c + I.rho2) a := by
  classical
  unfold budget
  split_ifs with h
  · rw [I.c_eq_d3_of_m_eq_one hm]
    exact h
  · by_contra he
    simp [s2xUpper,h,he] at ha

theorem pc1_budget (hm : I.m = 1) (star : A) (hs : X.Mid star)
    (a : A) (ha : pc1Upper X star a ≠ none) :
    X.aggregate a < budget X (I.c + I.rho2) a := by
  classical
  unfold budget
  split_ifs with h
  · rw [I.c_eq_d3_of_m_eq_one hm]
    exact h
  · have he : I.c + I.rho2 = I.d2 := by
      unfold K3Instance.rho2 K3Instance.c
      ring
    rw [he]
    by_cases heq : a = star
    · exact heq.symm ▸ hs.2
    · by_contra hu
      have hmid : ¬ X.Mid a := fun hma => hu hma.2
      simp [pc1Upper,heq,simultaneousCapUpper,h,hmid] at ha

theorem star_budget_warning (hm : I.m = 1) (star : A) (hs : X.Mid star) :
    pc1Upper X star star = some 1 ∧ ¬ X.aggregate star < I.c ∧
      X.aggregate star < I.c + I.rho2 := by
  have h : pc1Upper X star star = some 1 := by simp [pc1Upper]
  exact ⟨h,not_lt.mpr ((I.c_eq_d3_of_m_eq_one hm).trans_le hs.1),
    by unfold K3Instance.c K3Instance.rho2; linarith [hs.2]⟩

theorem graph_pumps (hm : I.m = 1) :
    ∃ pos : A → ℕ, Function.Injective pos ∧ IsTopologicalArcPosition tail head pos ∧
      ∀ (S : Finset V) (r : ℕ),
        (I.source ∉ S →
          through (X.commodity 2) pos (inCut tail head S) r ≤
            I.c * (1 + (((outCut tail head S).filter (fun a => pos a < r)).card : ℝ))) ∧
        ∀ B : A → ℝ, (∀ a ∈ outCut tail head S, X.aggregate a < B a) →
          (∑ i, through (X.commodity i) pos (inCut tail head S) r) ≤
            (if I.source ∈ S then 0 else I.d1 + I.d2 + I.c) +
              ∑ a ∈ (outCut tail head S).filter (fun a => pos a < r), B a := by
  obtain ⟨pos,hi,ht,h⟩ := graph X
  refine ⟨pos,hi,ht,fun S r => ⟨fun hs => ?_,fun B hb => ?_⟩⟩
  · have hp := h 2 S
    rw [if_neg hs] at hp
    rw [I.c_eq_d3_of_m_eq_one hm]
    exact hp.cascade r
  · have hp := Prefix.pump Finset.univ
      (fun (i : Commodity3) _ => h i S) B hb r
    have hc : (∑ i, if I.source ∈ S then 0 else I.demand i) =
        if I.source ∈ S then 0 else I.d1 + I.d2 + I.c := by
      by_cases hs : I.source ∈ S
      · simp [hs]
      · simp only [hs,if_false,Fin.sum_univ_three,I.c_eq_d3_of_m_eq_one hm]
        rfl
    rw [hc] at hp
    exact hp

end Msverify.Intervals
