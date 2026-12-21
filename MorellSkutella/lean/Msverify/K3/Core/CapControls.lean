/- Positive joint-selection controls on three cap counterexamples. -/
import Msverify.K3.Core.Counterexamples
import Msverify.K3.Core.CapCounterexamples
import Msverify.K3.Live.JointCarrier

namespace Msverify.K3.CoreCounterexamples

def passes (d e f c q x y z n u v w : ℤ) : Bool :=
  let m := x + y + z
  let h := c * n + f * w + c
  decide (q*c*x*e + c*y*d + z*d*e ≤ h*d*e ∧
    m ≤ h + (d - q*c) ∧
    u + v ≤ n ∧
    (m < e → u+v ≤ 1) ∧ (m < f → u+w ≤ 1) ∧
    (m < e+f-d → v+w ≤ 1) ∧ (m < e+f → u+v+w ≤ 2))

section
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

theorem checkJS (X : K3FractionalFlow tail head I)
    (D : Fin 3 → ℤ) (x : Fin 3 → A → ℤ) (c q : ℤ) (n : A → ℤ) (p : Fin 3 → A → ℤ)
    (hD : ∀ i, I.demand i = (D i : ℝ)) (hx : ∀ i a, X.commodity i a = (x i a : ℝ))
    (hc : I.c = (c : ℝ)) (hq : I.q = q)
    (hn : ∀ a, 0 ≤ n a)
    (hd : ∀ v, div tail head n v =
      (if v = I.source then q+1 else 0) - (if v = I.terminal 0 then q else 0) -
        (if v = I.terminal 1 then 1 else 0))
    (hp : ∀ i a, 0 ≤ p i a)
    (hb : ∀ i v, div tail head (p i) v = endpointBalance I.source (I.terminal i) 1 v)
    (ht : ∀ a, passes (D 0) (D 1) (D 2) c q (x 0 a) (x 1 a) (x 2 a)
      (n a) (p 0 a) (p 1 a) (p 2 a)) :
    JS.At X := by
  have h (i) := exists_directedPath_eq_integerUnitFlow tail head (I.terminal_ne_source i)
    I.dag (p i) (hp i) (hb i)
  choose P hP using h
  refine ⟨n,hn,fun v => by rw [hd,lowerSupply,hq],P 0,P 1,P 2,fun a => ?_⟩
  obtain ⟨ha,hb',hd',h1,h2,h3,h4⟩ := of_decide_eq_true (ht a)
  have x' : X.roundedAggregate a =
      q * (c : ℝ) * (x 0 a / (D 0 : ℝ)) + c * (x 1 a / (D 1 : ℝ)) + x 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    simp only [FoundationWindow.rounded,hq,hc,K3FractionalFlow.normalized,hx,hD]
  have x₀ : X.aggregate a = (x 0 a : ℝ) + x 1 a + x 2 a := by
    rw [K3FractionalFlow.aggregate,Fin.sum_univ_three,hx,hx,hx]
  have h₁ : I.rho1 = D 0 - q * (c : ℝ) := by
    change I.demand 0 - I.q * I.c = _
    rw [hD,hq,hc]
  have h₂ : I.e3 = D 2 := hD 2
  have h₃ : I.d1 = D 0 := hD 0
  have h₄ : I.d2 = D 1 := hD 1
  have h₅ : I.d3 = D 2 := hD 2
  rw [JS.Rows,JS.lower_iff,← hP,← hP,← hP,x',x₀,h₁,h₂,h₃,h₄,h₅,hc]
  refine ⟨⟨?_,?_⟩,hd',fun h => h1 ?_,fun h => h2 ?_,fun h => h3 ?_,fun h => h4 ?_⟩
  · have hd0 : 0 < (D 0 : ℝ) := (I.demand_pos 0).trans_eq (hD 0)
    have hd1 : 0 < (D 1 : ℝ) := (I.demand_pos 1).trans_eq (hD 1)
    have hh :
        (q:ℝ)*c*x 0 a*D 1 + c*(x 1 a:ℝ)*D 0 + x 2 a*(D 0:ℝ)*D 1 ≤
          (c*(n a:ℝ) + D 2*(p 2 a:ℝ)+c)*D 0*D 1 := by exact_mod_cast ha
    field_simp
    linarith
  · exact_mod_cast hb'
  all_goals exact_mod_cast h

end

namespace K05
open Arc

def step0 : Arc → ℤ
  | sh1 | h1h2 | h2t1 => 1
  | _ => 0
def step1 : Arc → ℤ
  | sg | gb | bt2 => 1
  | _ => 0
def step2 : Arc → ℤ
  | sg | gb | bo | oh1 | h1h2 | h2t3 => 1
  | _ => 0
def step3 : Arc → ℤ
  | sg | gb | bo | oh1 | h1h2 | h2t1 => 1
  | _ => 0

def chosen : Fin 3 → Arc → ℤ := ![step0, step1, step2]
def carrier (a : Arc) := step0 a + step1 a + step3 a

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem selection : JS.At flow := by
  refine checkJS flow demandZ commodityZ 6 2 carrier chosen
    (fun _ => rfl) (fun _ _ => rfl) ?_ regime_data.2.2.1 ?_ ?_ ?_ ?_ ?_
  · simpa using regime_data.2.1
  all_goals decide +kernel

theorem success : ∃ p : Routing tail head k3.source k3.terminal,
    FinalGood tail head flow p := JS.finalGood selection

end K05

namespace K38
open Arc

def step0 : Arc → ℤ
  | a0u1 | u1v1 | v1a1 | a1u2 | u2v2 | v2a2 | a2u3 | u3v3 | v3a3 | a3u4 | u4v4 | v4a4 | a4u5 | u5v5 | v5a5 | a5u6 | u6v6 | v6a6 | a6u7 | u7v7 | v7a7 | a7a8 | a8t1 => 1
  | _ => 0
def step1 : Arc → ℤ
  | a0a1 | a1a2 | a2a3 | a3a4 | a4a5 | a5a6 | a6a7 | a7a8 | a8t2 => 1
  | _ => 0
def step2 : Arc → ℤ
  | a0u1 | u1v1 | v1a1 | a1u2 | u2v2 | v2a2 | a2u3 | u3v3 | v3a3 | a3u4 | u4v4 | v4a4 | a4u5 | u5v5 | v5a5 | a5u6 | u6v6 | v6a6 | a6u7 | u7v8 | v8a8 | a8t3 => 1
  | _ => 0

def chosen : Fin 3 → Arc → ℤ := ![step0, step1, step2]
def carrier (a : Arc) := step0 a + step1 a

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem selection : JS.At flow := by
  refine checkJS flow demandZ commodityZ 244800 1 carrier chosen
    (fun _ => rfl) (fun _ _ => rfl) ?_ regime_data.2.2.1 ?_ ?_ ?_ ?_ ?_
  · simpa using regime_data.2.1
  all_goals decide +kernel

theorem success : ∃ p : Routing tail head k3.source k3.terminal,
    FinalGood tail head flow p := JS.finalGood selection

end K38

namespace K39
open Arc

def step0 : Arc → ℤ
  | h0h1 | h1h2 | h2h3 | h3t1 => 1
  | _ => 0
def step1 : Arc → ℤ
  | h0g10 | g10b1 | b1o1 | o1h1 | h1g20 | g20b2 | b2t2 => 1
  | _ => 0
def step2 : Arc → ℤ
  | h0g11 | g11b1 | b1o1 | o1h1 | h1g21 | g21b2 | b2o2 | o2h2 | h2h3 | h3t3 => 1
  | _ => 0
def step3 : Arc → ℤ
  | h0g11 | g11b1 | b1o1 | o1h1 | h1g21 | g21b2 | b2o2 | o2h2 | h2h3 | h3t1 => 1
  | _ => 0

def chosen : Fin 3 → Arc → ℤ := ![step0, step1, step2]
def carrier (a : Arc) := step0 a + step1 a + step3 a

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem selection : JS.At flow := by
  refine checkJS flow demandZ commodityZ 900 2 carrier chosen
    (fun _ => rfl) (fun _ _ => rfl) ?_ regime_data.2.2.1 ?_ ?_ ?_ ?_ ?_
  · simpa using regime_data.2.1
  all_goals decide +kernel

theorem success : ∃ p : Routing tail head k3.source k3.terminal,
    FinalGood tail head flow p := JS.finalGood selection

theorem joint_with_no_s2x : JS.At flow ∧ ¬Nonempty (Q1.S2XCappedCarrier flow) := by
  refine ⟨selection,?_⟩
  rintro ⟨C⟩
  have h := (Live.s2x_bounds_iff flow regime_data.1 C.carrier).mp (fun a => (C.bounds a).2)
  exact s2x_infeasible ⟨C.carrier,
    fun a => (flow.undiscountedLower_nonneg a).trans (C.bounds a).1,
    fun a => (C.bounds a).1,h.1,fun a ha => h.2 a ha.2,C.divergence⟩

end K39


end Msverify.K3.CoreCounterexamples
