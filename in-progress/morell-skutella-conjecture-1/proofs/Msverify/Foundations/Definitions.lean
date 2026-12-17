/-
# Definitions.lean — Stage 1 / F01

Exact finite definitions for the three-commodity program.  The fixed
commodity decomposition is a field of `K3FractionalFlow`; every derived
quantity takes that object explicitly, so no window can silently depend on
a different decomposition.
-/
import Msverify.Shared.SSUF

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- The three commodity indices, ordered as `0,1,2` for `1,2,3`. -/
abbrev Commodity3 := Fin 3

/-- Exact data of a three-commodity single-source DAG instance. -/
structure K3Instance where
  source : V
  terminal : Commodity3 → V
  demand : Commodity3 → ℝ
  dag : IsRankedDAG tail head
  terminal_ne_source : ∀ i, terminal i ≠ source
  demand_pos : ∀ i, 0 < demand i
  demand_order₁₂ : demand 1 ≤ demand 0
  demand_order₂₃ : demand 2 ≤ demand 1

namespace K3Instance

variable {tail head}

/-- Largest demand `d₁`. -/
def d1 (I : K3Instance tail head) : ℝ := I.demand 0

/-- Middle demand `d₂`. -/
def d2 (I : K3Instance tail head) : ℝ := I.demand 1

/-- Smallest demand `d₃`. -/
def d3 (I : K3Instance tail head) : ℝ := I.demand 2

theorem d1_pos (I : K3Instance tail head) : 0 < I.d1 :=
  I.demand_pos 0

theorem d2_pos (I : K3Instance tail head) : 0 < I.d2 :=
  I.demand_pos 1

theorem d3_pos (I : K3Instance tail head) : 0 < I.d3 :=
  I.demand_pos 2

theorem d2_le_d1 (I : K3Instance tail head) : I.d2 ≤ I.d1 :=
  I.demand_order₁₂

theorem d3_le_d2 (I : K3Instance tail head) : I.d3 ≤ I.d2 :=
  I.demand_order₂₃

/-- Integer multiplier `m = ⌊d₂/d₃⌋`. -/
noncomputable def m (I : K3Instance tail head) : ℤ :=
  ⌊I.d2 / I.d3⌋

/-- Rounded middle demand `e₂ = m d₃`. -/
noncomputable def e2 (I : K3Instance tail head) : ℝ :=
  (I.m : ℝ) * I.d3

/-- Integer multiplier `q = ⌊d₁/e₂⌋`. -/
noncomputable def q (I : K3Instance tail head) : ℤ :=
  ⌊I.d1 / I.e2⌋

/-- Rounded largest demand `e₁ = q e₂`. -/
noncomputable def e1 (I : K3Instance tail head) : ℝ :=
  (I.q : ℝ) * I.e2

/-- The smallest rounded demand is unchanged. -/
def e3 (I : K3Instance tail head) : ℝ := I.d3

/-- The carrier unit `c=e₂`. -/
noncomputable def c (I : K3Instance tail head) : ℝ := I.e2

/-- Largest-demand residual `ρ₁=d₁-e₁`. -/
noncomputable def rho1 (I : K3Instance tail head) : ℝ := I.d1 - I.e1

/-- Middle-demand residual `ρ₂=d₂-e₂`. -/
noncomputable def rho2 (I : K3Instance tail head) : ℝ := I.d2 - I.e2

/-- Exact open-regime predicate. -/
def OpenRegime (I : K3Instance tail head) : Prop :=
  0 < I.rho2

theorem one_le_m (I : K3Instance tail head) : (1 : ℤ) ≤ I.m := by
  rw [m]
  apply Int.le_floor.mpr
  have h := I.d3_le_d2
  have h3 := I.d3_pos
  rw [le_div_iff₀ h3]
  simpa using h

theorem e2_pos (I : K3Instance tail head) : 0 < I.e2 := by
  rw [e2]
  exact mul_pos (by exact_mod_cast I.one_le_m) I.d3_pos

theorem e2_le_d2 (I : K3Instance tail head) : I.e2 ≤ I.d2 := by
  rw [e2, m]
  have hfloor : (⌊I.d2 / I.d3⌋ : ℝ) ≤ I.d2 / I.d3 :=
    Int.floor_le _
  have h3 := I.d3_pos
  calc
    (⌊I.d2 / I.d3⌋ : ℝ) * I.d3
        ≤ (I.d2 / I.d3) * I.d3 :=
      mul_le_mul_of_nonneg_right hfloor h3.le
    _ = I.d2 := by field_simp

theorem rho2_nonneg (I : K3Instance tail head) : 0 ≤ I.rho2 := by
  rw [rho2]
  linarith [I.e2_le_d2]

theorem rho2_lt_e3 (I : K3Instance tail head) : I.rho2 < I.e3 := by
  have hfloor :
      I.d2 / I.d3 < (⌊I.d2 / I.d3⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h3 := I.d3_pos
  rw [div_lt_iff₀ h3] at hfloor
  change
    I.d2 - (⌊I.d2 / I.d3⌋ : ℝ) * I.d3 < I.d3
  nlinarith

theorem e3_le_e2 (I : K3Instance tail head) : I.e3 ≤ I.e2 := by
  rw [e3, e2]
  have hm : (1 : ℝ) ≤ (I.m : ℝ) := by exact_mod_cast I.one_le_m
  nlinarith [I.d3_pos]

theorem one_le_q (I : K3Instance tail head) : (1 : ℤ) ≤ I.q := by
  rw [q]
  apply Int.le_floor.mpr
  have h21 : I.e2 ≤ I.d1 :=
    I.e2_le_d2.trans I.d2_le_d1
  rw [le_div_iff₀ I.e2_pos]
  simpa using h21

theorem e1_pos (I : K3Instance tail head) : 0 < I.e1 := by
  rw [e1]
  exact mul_pos (by exact_mod_cast I.one_le_q) I.e2_pos

theorem e1_le_d1 (I : K3Instance tail head) : I.e1 ≤ I.d1 := by
  rw [e1, q]
  have hfloor : (⌊I.d1 / I.e2⌋ : ℝ) ≤ I.d1 / I.e2 :=
    Int.floor_le _
  calc
    (⌊I.d1 / I.e2⌋ : ℝ) * I.e2
        ≤ (I.d1 / I.e2) * I.e2 :=
      mul_le_mul_of_nonneg_right hfloor I.e2_pos.le
    _ = I.d1 := by field_simp [ne_of_gt I.e2_pos]

theorem rho1_nonneg (I : K3Instance tail head) : 0 ≤ I.rho1 := by
  rw [rho1]
  linarith [I.e1_le_d1]

theorem rho1_lt_c (I : K3Instance tail head) : I.rho1 < I.c := by
  have hfloor :
      I.d1 / I.e2 < (⌊I.d1 / I.e2⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [div_lt_iff₀ I.e2_pos] at hfloor
  rw [rho1, e1, q, c]
  nlinarith

end K3Instance

/-- A fixed commodity decomposition of a fractional three-commodity flow. -/
structure K3FractionalFlow (I : K3Instance tail head) where
  commodity : Commodity3 → A → ℝ
  nonneg : ∀ i a, 0 ≤ commodity i a
  divergence :
    ∀ i v,
      div tail head (commodity i) v =
        realEndpointBalance I.source (I.terminal i) (I.demand i) v

namespace K3FractionalFlow

variable {tail head}
variable {I : K3Instance tail head}

/-- Aggregate fractional load `x=∑ᵢxⁱ`. -/
def aggregate (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  ∑ i, X.commodity i a

/-- Normalized commodity load `pᵢ=xⁱ/dᵢ`. -/
noncomputable def normalized (X : K3FractionalFlow tail head I)
    (i : Commodity3) (a : A) : ℝ :=
  X.commodity i a / I.demand i

/-- The rounded aggregate `x'=e₁p₁+e₂p₂+x³`. -/
noncomputable def roundedAggregate
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  I.e1 * X.normalized 0 a +
    I.e2 * X.normalized 1 a +
    X.commodity 2 a

/-- Upper window `w`. -/
noncomputable def upperWindow
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  max
    (I.rho2 * (1 - X.normalized 1 a) -
      I.rho1 * X.normalized 0 a) 0

/-- Lower window `ℓ`. -/
noncomputable def lowerWindow
    (X : K3FractionalFlow tail head I) (a : A) : ℝ :=
  max
    (I.rho2 * X.normalized 1 a -
      I.rho1 * (1 - X.normalized 0 a)) 0

/-- The undiscounted lower integer window `n⁰_lo`. -/
noncomputable def undiscountedLower
    (X : K3FractionalFlow tail head I) (a : A) : ℤ :=
  ⌈max 0 (X.roundedAggregate a + X.lowerWindow a - I.c) / I.c⌉

/-- The undiscounted upper integer window `n⁰_hi`. -/
noncomputable def undiscountedUpper
    (X : K3FractionalFlow tail head I) (a : A) : ℤ :=
  max
    ⌊(X.roundedAggregate a + I.c - X.upperWindow a) / I.c⌋ 0

/-- Discounted load `β=x'−e₃ 1_{P₃}` for a fixed third path. -/
noncomputable def discountedLoad
    (X : K3FractionalFlow tail head I)
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℝ :=
  X.roundedAggregate a - I.e3 * (p3.flow a : ℝ)

/-- Discounted lower integer window `n_lo`. -/
noncomputable def discountedLower
    (X : K3FractionalFlow tail head I)
    (p3 : DirectedPath tail head I.source (I.terminal 2))
    (a : A) : ℤ :=
  ⌈max 0 (X.discountedLoad p3 a + X.lowerWindow a - I.c) / I.c⌉

/-- An arc is thin exactly when its aggregate load is below `d₃`. -/
def Thin (X : K3FractionalFlow tail head I) (a : A) : Prop :=
  X.aggregate a < I.d3

end K3FractionalFlow

/-- Integer supply `b=(q+1)1_s-q1_t₁-1_t₂`. -/
noncomputable def lowerSupply
    (I : K3Instance tail head) (v : V) : ℤ :=
  (if v = I.source then I.q + 1 else 0) -
    (if v = I.terminal 0 then I.q else 0) -
    if v = I.terminal 1 then 1 else 0

/-- Absorbed integer supply
`b̃=(q+2)1_s-q1_t₁-1_t₂-1_t₃`. -/
noncomputable def absorbedSupply
    (I : K3Instance tail head) (v : V) : ℤ :=
  (if v = I.source then I.q + 2 else 0) -
    (if v = I.terminal 0 then I.q else 0) -
    (if v = I.terminal 1 then 1 else 0) -
    if v = I.terminal 2 then 1 else 0

/-- Commodities whose selected path uses an arc. -/
def selectedCommodities
    {I : K3Instance tail head}
    (route : Routing tail head I.source I.terminal) (a : A) :
    Finset Commodity3 :=
  Finset.univ.filter fun i => a ∈ (route i).arcs

/-- Exact final-good predicate `|y_a-x_a|≤d₁` on every arc. -/
def FinalGood
    {I : K3Instance tail head}
    (X : K3FractionalFlow tail head I)
    (route : Routing tail head I.source I.terminal) : Prop :=
  ∀ a,
    |routingLoad tail head I.demand route a - X.aggregate a| ≤ I.d1

/-- Optional preprocessing predicate from D0.2.  No live theorem assumes
it: unreachable vertices may remain in the graph. -/
def AllVerticesSourceReachable
    (I : K3Instance tail head) : Prop :=
  ∀ v,
    Relation.ReflTransGen
      (fun u w => ∃ a, tail a = u ∧ head a = w) I.source v

end Msverify
