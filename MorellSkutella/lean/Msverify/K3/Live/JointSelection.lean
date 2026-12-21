/- JointSelection.md G.1–G.2 and the actual graph implications A01–A03. -/
import Msverify.Foundations.K3Decomposition
import Msverify.EstablishedBounds.Aggregate
import Msverify.K3.Core.T3Reduction

namespace Msverify
open ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

theorem K3Instance.open_iff_not_divisible (I : K3Instance tail head) :
    I.OpenRegime ↔ ¬RealDivides I.d3 I.d2 := by
  constructor
  · rintro h ⟨z,hz⟩
    have he : I.m = z := by
      unfold K3Instance.m
      rw [hz, mul_div_cancel_right₀ _ I.d3_pos.ne', Int.floor_intCast]
    unfold K3Instance.OpenRegime K3Instance.rho2 K3Instance.e2 at h
    rw [he, ← hz] at h
    simp at h
  · intro h
    have hr := I.rho2_nonneg
    exact lt_of_le_of_ne hr fun he => h ⟨I.m, sub_eq_zero.mp he.symm⟩

namespace JS
/-- The lower row constrains the original load as well as the rounded one. -/
theorem lower_iff (X : K3FractionalFlow tail head I) (a : A) (w : ℝ) :
    X.roundedAggregate a + X.lowerWindow a - I.c ≤ w ↔
      X.roundedAggregate a ≤ w + I.c ∧ X.aggregate a ≤ w + I.c + I.rho1 := by
  have h := (k3_window_certificate X (X.pathDecomposition tail head)).load_difference a
  unfold K3FractionalFlow.lowerWindow
  rw [sub_le_iff_le_add, add_max, max_le_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith

/-- A useful stronger lower estimate before restoring the two largest demands. -/
theorem lower_estimate {X : K3FractionalFlow tail head I} (S : T3IntegerSolution X) (a : A) :
    X.aggregate a ≤ I.d1 + I.c * ((S.first a : ℝ) + S.second a) +
      I.d3 * (S.third a : ℝ) := by
  have h := ((lower_iff X a _).mp (S.lower_row a)).2
  have hc : 0 < I.c := I.e2_pos
  have hu : (S.carrier a : ℝ) - S.first a - S.second a ≤ (I.q : ℝ) - 1 := by
    exact_mod_cast S.full_value_row a
  have hd : I.d1 = I.q * I.c + I.rho1 := by
    unfold K3Instance.rho1 K3Instance.e1 K3Instance.c
    ring
  unfold K3Instance.e3 at h
  linarith [mul_le_mul_of_nonneg_left hu hc.le]

/-- Historical K09a fails as scalar reasoning. This is not a graph example. -/
theorem scalar_slot_failure :
    let c : ℝ := 2
    let q : ℤ := 1
    let n : ℤ := 2
    let Q : ℤ := 1
    let R : ℤ := 0
    let P : ℤ := 0
    let x := (3 : ℝ) + 3 + 2 * (1/2)
    let xr := c + c + 2 * (1/2)
    let lower := max ((1 : ℝ) * 1 - 1 * (1 - 1)) 0
    Q + R ≤ n ∧ n ≤ q + 1 ∧ q + R < n ∧
      xr + lower - c ≤ c * n + 2 * P ∧
      3 < x - (3 * (Q : ℝ) + 3 * (R : ℝ) + 2 * (P : ℝ)) := by
  norm_num


def Rows (X : K3FractionalFlow tail head I) (n : A → ℤ)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (P : DirectedPath tail head I.source (I.terminal 2)) (a : A) : Prop :=
  X.roundedAggregate a + X.lowerWindow a - I.c ≤
    I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) ∧
  Q.flow a + R.flow a ≤ n a ∧
  (X.aggregate a < I.d2 → Q.flow a + R.flow a ≤ 1) ∧
  (X.aggregate a < I.d3 → Q.flow a + P.flow a ≤ 1) ∧
  (X.aggregate a < I.d2 + I.d3 - I.d1 → R.flow a + P.flow a ≤ 1) ∧
  (X.aggregate a < I.d2 + I.d3 → Q.flow a + R.flow a + P.flow a ≤ 2)

/-- The original G.1 requirements, without a thin cap or a full-value row. -/
def At (X : K3FractionalFlow tail head I) : Prop :=
  ∃ n : A → ℤ, (∀ a, 0 ≤ n a) ∧ (∀ v, div tail head n v = lowerSupply tail head I v) ∧
    ∃ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1))
      (P : DirectedPath tail head I.source (I.terminal 2)), ∀ a, Rows X n Q R P a

def Fails (X : K3FractionalFlow tail head I) : Prop :=
  ∀ n : A → ℤ, (∀ a, 0 ≤ n a) → (∀ v, div tail head n v = lowerSupply tail head I v) →
    ∀ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1))
      (P : DirectedPath tail head I.source (I.terminal 2)), ∃ a,
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) <
        X.roundedAggregate a + X.lowerWindow a - I.c ∨
      n a < Q.flow a + R.flow a ∨
      (X.aggregate a < I.d2 ∧ 1 < Q.flow a + R.flow a) ∨
      (X.aggregate a < I.d3 ∧ 1 < Q.flow a + P.flow a) ∨
      (X.aggregate a < I.d2 + I.d3 - I.d1 ∧ 1 < R.flow a + P.flow a) ∨
      (X.aggregate a < I.d2 + I.d3 ∧ 2 < Q.flow a + R.flow a + P.flow a)

omit [Fintype V] in
theorem fails_iff (X : K3FractionalFlow tail head I) : Fails X ↔ ¬At X := by
  unfold Fails At
  simp only [not_exists, not_and, not_forall]
  simp only [Rows, not_and_or, not_le, not_forall, exists_prop]

theorem iff_integer (X : K3FractionalFlow tail head I) :
    At X ↔ Nonempty (T3IntegerSolution X) := by
  constructor
  · rintro ⟨n,hn,hdiv,Q,R,P,h⟩
    have hdom := fun a => (h a).2.1
    refine ⟨⟨n,Q.flow,R.flow,P.flow,hn,hdiv,Q.flow_nonneg,Q.div_flow tail head,
      R.flow_nonneg,R.div_flow tail head,P.flow_nonneg,P.div_flow tail head,
      fun a => (h a).1, hdom, ?_,fun a => (h a).2.2.1,fun a => (h a).2.2.2.1,
      fun a => (h a).2.2.2.2.1,fun a => (h a).2.2.2.2.2⟩⟩
    intro a
    have hc := unitsOfN_slot_cap n hn hdiv Q R hdom a
    have hf := unitsOfN_forced_first n hn hdiv Q R hdom a
    have hQ := Q.flow_nonneg a
    omega
  · rintro ⟨S⟩
    obtain ⟨Q,R,P,hQ,hR,hP,hdom,hlower,_⟩ := S.paths_and_thresholds
    refine ⟨S.carrier,S.carrier_nonneg,S.carrier_div,Q,R,P,fun a =>
      ⟨hlower a,hdom a,?_,?_,?_,?_⟩⟩
    · rw [← hQ a, ← hR a]
      exact S.first_second_row a
    · rw [← hQ a, ← hP a]
      exact S.first_third_row a
    · rw [← hR a, ← hP a]
      exact S.second_third_row a
    · rw [← hQ a, ← hR a, ← hP a]
      exact S.triple_row a

theorem iff_noGap (X : K3FractionalFlow tail head I) (ho : I.OpenRegime) :
    At X ↔ T3NoGapAt X := by
  rw [iff_integer]
  exact ⟨fun h _ => h, integerT3Solution_of_noGap X (X.pathDecomposition tail head) ho⟩

theorem finalGood {X : K3FractionalFlow tail head I} (h : At X) :
    ∃ r : Routing tail head I.source I.terminal, FinalGood tail head X r := by
  obtain ⟨S⟩ := (iff_integer X).mp h
  exact finalGood_of_integerT3Solution X (X.pathDecomposition tail head) S

def Conjecture : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
    I.OpenRegime → At X

def Counterexample : Prop :=
  ∃ (V A : Type) (fv : Fintype V) (fa : Fintype A) (ev : DecidableEq V) (ea : DecidableEq A)
    (tail head : A → V),
    letI := fv
    letI := fa
    letI := ev
    letI := ea
    ∃ (I : K3Instance tail head) (X : K3FractionalFlow tail head I), I.OpenRegime ∧ Fails X

theorem negation : Counterexample ↔ ¬ Conjecture := by
  unfold Counterexample Conjecture
  simp only [not_forall, exists_prop, fails_iff]

def Branch (p : ℤ → ℤ → Prop) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
    I.OpenRegime → p I.m I.q → At X

theorem cases_iff : Conjecture ↔
    Branch (fun m q => m = 1 ∧ q = 1) ∧
    Branch (fun m q => m = 1 ∧ 2 ≤ q) ∧
    Branch (fun m q => 2 ≤ m ∧ q = 1) ∧
    Branch (fun m q => 2 ≤ m ∧ 2 ≤ q) := by
  constructor
  · intro h
    have restrict (p : ℤ → ℤ → Prop) : Branch p := by
      intro V A fv fa ev ea t u K X ho _
      exact h V A t u K X ho
    exact ⟨restrict _,restrict _,restrict _,restrict _⟩
  · rintro ⟨h11,h12,h21,h22⟩ V A fv fa ev ea t u K X ho
    have hm := K.one_le_m
    have hq := K.one_le_q
    by_cases h : K.m = 1
    · by_cases h' : K.q = 1
      · exact h11 V A t u K X ho ⟨h,h'⟩
      · exact h12 V A t u K X ho ⟨h,by omega⟩
    · by_cases h' : K.q = 1
      · exact h21 V A t u K X ho ⟨by omega,h'⟩
      · exact h22 V A t u K X ho ⟨by omega,by omega⟩

theorem three_of_JS (h : Conjecture) : C1.ThreeDemands := by
  apply C1.threeDemands_of_finalGood
  intro V A fv fa ev ea t u K X
  by_cases ho : K.OpenRegime
  · exact finalGood (h V A t u K X ho)
  · have hd := not_not.mp (mt K.open_iff_not_divisible.mpr ho)
    have hs : Antitone K.demand := by
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      fin_cases i
      · exact K.demand_order₁₂
      · exact K.demand_order₂₃
    exact EstablishedBounds.three_divisible t u K.dag K.terminal_ne_source
      K.demand_pos hs (X.isFractional t u) hd

end JS
end Msverify
