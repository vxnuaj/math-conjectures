/- Lower-row ablations. See Dual.md for the exact scope. -/
import Msverify.K3.Q2.DualGraph
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Relaxed
open Selectors JointFractional Crossing Dual

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A}

def LevelThree {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (L : A → ℤ) : Prop :=
  ∀ a, 0 ≤ L a ∧ L a ≤ 3 ∧ (X.Thin a → L a = 0) ∧ (X.Mid a → L a ≤ 1) ∧
    (L a : ℝ) < RealProjection.total X.normalized a + 1 ∧
    (0 < L a → I.d3 * L a < X.aggregate a) ∧
    I.d1 * max ((L a : ℝ) - 1) 0 ≤ X.aggregate a

def Extras {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (L : A → ℤ) : Prop :=
  ∀ a, (0 < L a → I.d3 * L a < X.aggregate a - I.rho1 * X.normalized 0 a) ∧
    (RealProjection.total X.normalized a < (L a : ℝ) → L a = 2)

def Carrier {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (L N : A → ℤ) : Prop :=
  (∀ a, 0 ≤ N a ∧ L a ≤ N a ∧ (X.Thin a → N a ≤ 1) ∧ (X.Mid a → N a ≤ 2)) ∧
    ∀ v, div tail head N v = allBalance I.source I.terminal v

def Blocks {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (L N : A → ℤ) : Prop :=
  LevelThree X L ∧ Carrier X L N ∧ L ≠ X.undiscountedLower ∧
    (¬ ∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid L y) ∧
    ∃ p : Routing tail head I.source I.terminal,
      PathFeasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower p

omit [Fintype V] [DecidableEq A] in
theorem total_eq (h : G.Sound) (a : A) :
    RealProjection.total h.X.normalized a = (G.normalized a : ℝ) / G.D := by
  simp only [RealProjection.total,RealProjection.blueTotal,h.normalized_eq,Sample.normalized]
  push_cast
  ring

omit [Fintype V] [DecidableEq A] in
theorem level (h : G.Sound) (L : A → ℤ)
    (H : ∀ a, 0 ≤ L a ∧ L a ≤ 3 ∧ (a ∈ G.rules.thin → L a = 0) ∧
      (a ∈ G.rules.mid → L a ≤ 1) ∧ L a * G.D < G.normalized a + G.D ∧
      (0 < L a → G.d 2 * L a * G.D < G.original a) ∧
      G.d 0 * max (L a - 1) 0 * G.D ≤ G.original a) : LevelThree h.X L := by
  intro a
  obtain ⟨hl,hu,ht,hm,h1,h2,h3⟩ := H a
  rw [h.thin_eq,h.mid_eq,total_eq,h.aggregate_eq]
  refine ⟨hl,hu,ht,hm,?_,fun ha => ?_,?_⟩
  · rw [← sub_lt_iff_lt_add,lt_div_iff₀ h.Dpos,sub_mul,one_mul,sub_lt_iff_lt_add]
    exact_mod_cast h1
  · rw [lt_div_iff₀ h.Dpos]
    change (G.d 2 : ℝ) * L a * G.D < _
    exact_mod_cast h2 ha
  · rw [le_div_iff₀ h.Dpos]
    change (G.d 0 : ℝ) * _ * G.D ≤ _
    exact_mod_cast h3

omit [Fintype V] [DecidableEq A] in
theorem extras (h : G.Sound) (L : A → ℤ)
    (H : ∀ a, (0 < L a → G.d 2 * L a * G.D <
      G.original a - (G.d 0 - G.d 2) * G.u 0 a) ∧
      (G.normalized a < L a * G.D → L a = 2)) : Extras h.X L := by
  intro a
  rw [total_eq,h.aggregate_eq,h.normalized_eq]
  have hr : h.K.rho1 = (G.d 0 : ℝ) - G.d 2 := by
    rw [K3Instance.rho1,K3Instance.e1,h.q_one,h.e2_eq,Int.cast_one,one_mul]
    rfl
  rw [hr,← mul_div_assoc,← sub_div,lt_div_iff₀ h.Dpos,div_lt_iff₀ h.Dpos]
  constructor
  · intro ha
    change (G.d 2 : ℝ) * L a * G.D < _
    exact_mod_cast (H a).1 ha
  · intro ha
    exact (H a).2 (by exact_mod_cast ha)

theorem obstruction (h : G.Sound) (L N : A → ℤ) (l : Triple A)
    (hl : LevelThree h.X L)
    (hc : ∀ a, 0 ≤ N a ∧ L a ≤ N a ∧
      (a ∈ G.rules.thin → N a ≤ 1) ∧ (a ∈ G.rules.mid → N a ≤ 2))
    (hb : ∀ v, div G.tail G.head N v = allBalance G.s G.t v)
    (hne : L ≠ G.rules.lower)
    (hp : l ∈ routes G.tab G.t ∧ (G.rules.test l).good = true)
    (φ ψ : V → ℝ) (μ β : A → ℝ)
    (ha : Admissible G.tail G.head G.rules.T G.rules.M φ ψ μ 0 β)
    (hv : value G.rules.T G.rules.M L φ ψ μ 0 β (blueDemand G.s G.t) (redDemand G.s G.t) < 0) :
    Blocks h.X L N := by
  refine ⟨hl,?_,?_,?_,?_⟩
  · unfold Carrier
    rw [h.thin_eq,h.mid_eq]
    exact ⟨hc,hb⟩
  · rwa [h.lower_eq]
  · rw [h.thin_eq,h.mid_eq,joint h.K.dag h.K.terminal_ne_source]
    exact fun H => hv.not_ge (H φ ψ μ 0 β ha)
  · obtain ⟨p,he⟩ := h.table.decode hp.1
    refine ⟨p,?_⟩
    rw [h.thin_eq,h.mid_eq,h.lower_eq]
    exact (Rules.good_iff (r := G.rules) h.covers p).mp (he.symm ▸ hp.2)

end Msverify.K3.Q2.Relaxed
