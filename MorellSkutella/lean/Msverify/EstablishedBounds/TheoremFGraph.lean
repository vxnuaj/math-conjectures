/-
B10 and B11 for a single global graph leaf.
See TheoremF.md for the construction and the outstanding B11a premise.
-/
import Msverify.EstablishedBounds.TheoremF
import Msverify.Foundations.K3Decomposition
import Msverify.K3.Core.UnitsOfNFull
import Msverify.Shared.IntegralFlowDecomposition

namespace Msverify.EstablishedBounds.TheoremF

open K3Instance K3FractionalFlow
noncomputable section

/-- A strict one-unit box is exactly the floor/ceiling box, including
the case of a grid point where the only choice is the point itself. -/
theorem unit_box_iff (x : ℝ) (n : ℤ) :
    |(n : ℝ) - x| < 1 ↔ ⌊x⌋ ≤ n ∧ n ≤ ⌈x⌉ := by
  rw [abs_lt]
  constructor
  · intro h
    constructor
    · have : (⌊x⌋ : ℝ) < (n : ℝ) + 1 := by linarith [Int.floor_le x]
      have hi : ⌊x⌋ < n + 1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) < (⌈x⌉ : ℝ) + 1 := by linarith [Int.le_ceil x]
      have hi : n < ⌈x⌉ + 1 := by exact_mod_cast this
      omega
  · rintro ⟨h₁,h₂⟩
    have h₁' : (⌊x⌋ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h₁
    have h₂' : (n : ℝ) ≤ (⌈x⌉ : ℝ) := by exact_mod_cast h₂
    constructor <;> linarith [Int.lt_floor_add_one x, Int.ceil_lt_add_one x]

theorem second_box_iff {m : ℤ} (hm : 0 < m) (x n : ℤ) :
    |m * n - x| < m ↔ ⌊(x : ℝ) / m⌋ ≤ n ∧ n ≤ ⌈(x : ℝ) / m⌉ := by
  rw [← unit_box_iff]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (n : ℝ) - (x : ℝ) / m = ((m : ℝ) * n - x) / m := by field_simp
  rw [h, abs_div, abs_of_pos hm', div_lt_iff₀ hm', one_mul]
  exact_mod_cast Iff.rfl

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

/-- Integer counts z and g are measured in d₃- and e₂-units respectively.
The labels use actual paths. The last two paths peeled from g together
use at most g, which is exactly support of P₂ and then P₁. -/
structure GraphLeaf (X : K3FractionalFlow tail head I) where
  route : Routing tail head I.source I.terminal
  z : A → ℤ
  g : A → ℤ
  first : ∀ a, |(z a : ℝ) - X.roundedAggregate a / I.d3| < 1
  first_balance : ∀ v, div tail head z v =
    I.m * lowerSupply tail head I v + endpointBalance I.source (I.terminal 2) 1 v
  peel₃ : ∀ a, (route 2).flow a ≤ z a
  second : ∀ a, |I.m * g a - (z a - (route 2).flow a)| < I.m
  second_balance : ∀ v, div tail head g v = lowerSupply tail head I v
  peel₁₂ : ∀ a, (route 0).flow a + (route 1).flow a ≤ g a

/-- Remainder in physical units. -/
def remainder (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  X.roundedAggregate a - (⌊X.roundedAggregate a / I.d3⌋ : ℝ) * I.d3

theorem remainder_bounds (X : K3FractionalFlow tail head I) (a : A) :
    0 ≤ remainder X a ∧ remainder X a < I.d3 := by
  have hl := (le_div_iff₀ I.d3_pos).mp (Int.floor_le (X.roundedAggregate a / I.d3))
  have hu := (div_lt_iff₀ I.d3_pos).mp (Int.lt_floor_add_one (X.roundedAggregate a / I.d3))
  unfold remainder
  constructor <;> linarith

namespace GraphLeaf

variable {X : K3FractionalFlow tail head I} (L : GraphLeaf X)

def α (a : A) : ℝ := (L.z a : ℝ) * I.d3 - X.roundedAggregate a

def β (a : A) : ℝ :=
  ((I.m * L.g a - (L.z a - (L.route 2).flow a) : ℤ) : ℝ) * I.d3

def σ (a : A) : ℝ :=
  (L.g a : ℝ) * I.e2 + ((L.route 2).flow a : ℝ) * I.d3 - X.roundedAggregate a

/-- Post-peel counts in e₂-units. -/
def n (a : A) : ℤ := L.g a - (L.route 1).flow a

theorem alpha_choice (a : A) :
    L.α a = -remainder X a ∨
      (0 < remainder X a ∧ L.α a = I.d3 - remainder X a) := by
  let t := X.roundedAggregate a / I.d3
  have h : |(L.z a : ℝ) - t| < 1 := L.first a
  have hlo := ((unit_box_iff t (L.z a)).mp h).1
  have hup : (L.z a : ℝ) < (⌊t⌋ : ℝ) + 2 := by
    linarith [(abs_lt.mp h).2, Int.lt_floor_add_one t]
  have hu : L.z a < ⌊t⌋ + 2 := by exact_mod_cast hup
  have hz : L.z a = ⌊t⌋ ∨ L.z a = ⌊t⌋ + 1 := by omega
  rcases hz with hz | hz
  · left
    unfold α remainder
    rw [hz]
    dsimp [t]
    ring
  · right
    have lt := (abs_lt.mp h).2
    rw [hz] at lt
    push_cast at lt
    have hpos : (⌊t⌋ : ℝ) < t := by linarith
    constructor
    · exact sub_pos.mpr ((lt_div_iff₀ I.d3_pos).mp hpos)
    · unfold α remainder
      rw [hz]
      push_cast
      dsimp [t]
      ring

theorem beta_bounds (a : A) :
    -(I.e2 - I.d3) ≤ L.β a ∧ L.β a ≤ I.e2 - I.d3 := by
  let k := I.m * L.g a - (L.z a - (L.route 2).flow a)
  have hk : |k| < I.m := L.second a
  have h : |k| ≤ I.m - 1 := by omega
  have h' : |(k : ℝ)| ≤ (I.m : ℝ) - 1 := by exact_mod_cast h
  have lo := mul_le_mul_of_nonneg_right (abs_le.mp h').1 I.d3_pos.le
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp h').2 I.d3_pos.le
  change -(I.e2 - I.d3) ≤ (k : ℝ) * I.d3 ∧ (k : ℝ) * I.d3 ≤ I.e2 - I.d3
  unfold K3Instance.e2
  constructor <;> linarith

omit [Fintype V] in
theorem sigma_eq (a : A) : L.σ a = L.α a + L.β a := by
  unfold σ α β K3Instance.e2
  push_cast
  ring

omit [Fintype V] in
theorem g_nonneg (a : A) : 0 ≤ L.g a :=
  le_trans (add_nonneg ((L.route 0).flow_nonneg a) ((L.route 1).flow_nonneg a)) (L.peel₁₂ a)

theorem n_bounds (a : A) : (L.route 0).flow a ≤ L.n a ∧ L.n a ≤ I.q := by
  have hu := unitsOfN_slot_cap (I := I) L.g L.g_nonneg L.second_balance
    (L.route 0) (L.route 1) L.peel₁₂ a
  have hl := L.peel₁₂ a
  unfold n
  omega

theorem full (a : A) (h : L.n a = I.q) : (L.route 0).flow a = 1 :=
  unitsOfN_forced_first (I := I) L.g L.g_nonneg L.second_balance
    (L.route 0) (L.route 1) L.peel₁₂ a h

theorem n_nonneg (a : A) : 0 ≤ L.n a :=
  le_trans ((L.route 0).flow_nonneg a) (L.n_bounds a).1

/-- Scalar data are derived from the graph and the same path tuple on
all arcs. No independent choice of scalar fields is made here. -/
def data (a : A) : LeafArcData ℝ where
  e1 := I.e1
  e2 := I.e2
  e3 := I.d3
  ρ1 := I.rho1
  ρ2 := I.rho2
  p1 := X.normalized 0 a
  p2 := X.normalized 1 a
  f := remainder X a
  α := L.α a
  β := L.β a
  σ := L.σ a
  h := (L.n a : ℝ) * I.e2
  q := I.q.toNat
  n := (L.n a).toNat
  onP1 := decide ((L.route 0).flow a = 1)
  onP2 := decide ((L.route 1).flow a = 1)
  e3_pos := I.d3_pos
  e3_le_e2 := I.e3_le_e2
  e1_eq := by
    have h : ((I.q.toNat : ℕ) : ℝ) = (I.q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ I.q by have := I.one_le_q; omega)
    rw [h]
    rfl
  q_pos := by have := I.one_le_q; omega
  h_eq := by
    have h : (((L.n a).toNat : ℕ) : ℝ) = (L.n a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (L.n_nonneg a)
    rw [h]
  n_le_q := Int.toNat_le_toNat (L.n_bounds a).2
  onP1_support := by
    intro h
    have hp := of_decide_eq_true h
    have hl := (L.n_bounds a).1
    omega
  full_forced := by
    intro h
    apply decide_eq_true
    apply L.full
    have hn := L.n_nonneg a
    have hq := I.one_le_q
    omega
  ρ1_nonneg := I.rho1_nonneg
  ρ2_nonneg := I.rho2_nonneg
  ρ2_lt_e3 := I.rho2_lt_e3
  demand_order := by
    unfold K3Instance.rho1 K3Instance.rho2
    linarith [I.d2_le_d1]
  p1_nonneg := X.normalized_nonneg 0 a
  p1_le_one := X.normalized_le_one (X.pathDecomposition tail head) 0 a
  p2_nonneg := X.normalized_nonneg 1 a
  p2_le_one := X.normalized_le_one (X.pathDecomposition tail head) 1 a
  f_nonneg := (remainder_bounds X a).1
  f_lt_e3 := (remainder_bounds X a).2
  alpha_choice := L.alpha_choice a
  beta_lower := (L.beta_bounds a).1
  beta_upper := (L.beta_bounds a).2
  sigma_eq := L.sigma_eq a

def scalarLeaf : PeelRoundLeaf A ℝ := ⟨L.data⟩

theorem data_d1 (a : A) : (L.data a).d1 = I.d1 := by
  change I.e1 + I.rho1 = I.d1
  unfold K3Instance.rho1
  ring

theorem data_w (a : A) : (L.data a).w = X.upperWindow a := rfl
theorem data_ell (a : A) : (L.data a).ell = X.lowerWindow a := rfl

theorem on_first (a : A) :
    (L.data a).onP1 = true ↔ (L.route 0).flow a = 1 := decide_eq_true_iff

theorem on_second (a : A) :
    (L.data a).onP2 = true ↔ (L.route 1).flow a = 1 := decide_eq_true_iff

theorem off_first (a : A) :
    (L.data a).onP1 = false ↔ (L.route 0).flow a = 0 := by
  rw [← Bool.not_eq_true, L.on_first]
  have := (L.route 0).flow_eq_zero_or_one a
  omega

theorem off_second (a : A) :
    (L.data a).onP2 = false ↔ (L.route 1).flow a = 0 := by
  rw [← Bool.not_eq_true, L.on_second]
  have := (L.route 1).flow_eq_zero_or_one a
  omega

/-- Recover the physical discrepancy, including both residual terms. -/
theorem true_deviation (a : A) :
    (L.data a).trueDeviation =
      routingLoad tail head I.demand L.route a - X.aggregate a := by
  have e₁ : (indicator (L.data a).onP1 : ℝ) = ((L.route 0).flow a : ℝ) := by
    rcases (L.route 0).flow_eq_zero_or_one a with h | h
    · simp [indicator, (L.off_first a).mpr h, h]
    · simp [indicator, (L.on_first a).mpr h, h]
  have e₂ : (indicator (L.data a).onP2 : ℝ) = ((L.route 1).flow a : ℝ) := by
    rcases (L.route 1).flow_eq_zero_or_one a with h | h
    · simp [indicator, (L.off_second a).mpr h, h]
    · simp [indicator, (L.on_second a).mpr h, h]
  unfold LeafArcData.trueDeviation LeafArcData.divisibleDeviation
  rw [e₁, e₂]
  simp [data, σ, n, routingLoad, K3FractionalFlow.aggregate, Fin.sum_univ_succ,
    K3FractionalFlow.roundedAggregate, K3Instance.rho1, K3Instance.rho2, K3Instance.d1,
    K3Instance.d2, K3Instance.d3]
  rw [X.commodity_eq_demand_mul_normalized 0 a, X.commodity_eq_demand_mul_normalized 1 a]
  ring

theorem good_iff :
    L.scalarLeaf.Good ↔ FinalGood tail head X L.route := by
  unfold PeelRoundLeaf.Good FinalGood scalarLeaf
  simp only [LeafArcData.Good, L.true_deviation, L.data_d1, abs_le]

/-- The exact graph form of the mixed B11 hypothesis. -/
def Coupled : Prop :=
  ∀ a, ((L.route 0).flow a = 1 → (L.route 1).flow a = 1 →
    L.σ a ≤ I.e2 - X.upperWindow a) ∧
    ((L.route 1).flow a = 0 → X.lowerWindow a - I.e2 ≤ L.σ a)

theorem coupled_iff : L.Coupled ↔ L.scalarLeaf.CoupledSafe := by
  unfold Coupled PeelRoundLeaf.CoupledSafe scalarLeaf
  simp only [LeafArcData.CoupledSafe, L.on_first, L.on_second, L.off_second,
    L.data_w, L.data_ell]
  rfl

theorem finalGood_of_coupled (h : L.Coupled) : FinalGood tail head X L.route :=
  L.good_iff.mp (L.scalarLeaf.good_of_coupled_safe (L.coupled_iff.mp h))

theorem finalGood_of_first
    (h : ∀ a, X.lowerWindow a - I.d3 ≤ L.α a ∧ L.α a ≤ I.d3 - X.upperWindow a) :
    FinalGood tail head X L.route :=
  L.good_iff.mp (L.scalarLeaf.good_of_levelOne_safe h)

/-- Exact graph criterion. The upper and lower checks have different
endpoint counts and include both membership tests. -/
theorem finalGood_iff :
    FinalGood tail head X L.route ↔ ∀ a,
      ((L.route 0).flow a = 1 → (L.route 1).flow a = 1 → L.n a = 1 →
        L.σ a ≤ I.e2 - X.upperWindow a) ∧
      ((L.route 0).flow a = 0 → (L.route 1).flow a = 0 → L.n a + 1 = I.q →
        X.lowerWindow a - I.e2 ≤ L.σ a) := by
  rw [← L.good_iff]
  apply forall_congr'
  intro a
  have hq := I.one_le_q
  have hn := L.n_nonneg a
  have h1 : (L.data a).n = 1 ↔ L.n a = 1 := by
    change (L.n a).toNat = 1 ↔ _
    omega
  have h2 : (L.data a).n + 1 = (L.data a).q ↔ L.n a + 1 = I.q := by
    change (L.n a).toNat + 1 = I.q.toNat ↔ _
    omega
  change (L.data a).Good ↔ _
  rw [LeafArcData.good_iff, L.on_first, L.on_second, L.off_first, L.off_second, h1, h2]
  rfl

/-- Upper half of F′ on the actual paths, with the sharp count condition. -/
theorem upper_damage (a : A)
    (h : I.d1 < routingLoad tail head I.demand L.route a - X.aggregate a) :
    (L.route 0).flow a = 1 ∧ (L.route 1).flow a = 1 ∧ L.n a = 1 ∧
      0 < X.upperWindow a ∧ I.e2 - X.upperWindow a < L.σ a ∧
      I.d3 - X.upperWindow a < L.α a := by
  rw [← L.true_deviation, ← L.data_d1 a] at h
  obtain ⟨hp, hr, hw, hs, ha⟩ := (L.data a).upper_damage_necessity h
  have hn : (L.n a).toNat = 1 := ((L.data a).upper_damage_iff.mp h).2.2.1
  exact ⟨(L.on_first a).mp hp, (L.on_second a).mp hr, by omega, hw, hs, ha⟩

/-- Lower half of F′ on the actual paths, with the sharp count condition. -/
theorem lower_damage (a : A)
    (h : routingLoad tail head I.demand L.route a - X.aggregate a < -I.d1) :
    (L.route 0).flow a = 0 ∧ (L.route 1).flow a = 0 ∧ L.n a + 1 = I.q ∧
      0 < X.lowerWindow a ∧ L.σ a < X.lowerWindow a - I.e2 ∧
      L.α a < X.lowerWindow a - I.d3 := by
  rw [← L.true_deviation, ← L.data_d1 a] at h
  obtain ⟨hp, hr, hw, hs, ha⟩ := (L.data a).lower_damage_necessity h
  have hn : (L.n a).toNat + 1 = I.q.toNat := ((L.data a).lower_damage_iff.mp h).2.2.1
  have hq := I.one_le_q
  have hl := L.n_nonneg a
  exact ⟨(L.off_first a).mp hp, (L.off_second a).mp hr, by omega, hw, hs, ha⟩

end GraphLeaf

/-- B11a, the unresolved joint existence statement on actual graphs.
A single leaf must meet the mixed hypotheses at every arc. -/
def CoupledFeasibility : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
    ∃ L : GraphLeaf X, L.Coupled

/-- B11. The premise includes equal demands, repeated
destinations and the divisible case. -/
theorem threeDemands_of_coupled (h : CoupledFeasibility) : C1.ThreeDemands := by
  apply C1.threeDemands_of_finalGood
  intro V A _ _ _ _ tail head K X
  obtain ⟨L,hL⟩ := h V A tail head K X
  exact ⟨L.route, L.finalGood_of_coupled hL⟩

end
end Msverify.EstablishedBounds.TheoremF
