/- A bad two-exit prefix forces a detour missing the light feeder's tail. -/
import Msverify.K3.Independent.PrefixDetour

namespace Msverify.K3.Detour

open Finset Frontier Omit Independent.Suffix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {ρ : V → ℕ} {C : Finset V} {H g e k : A}
  {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}

theorem prepare (h : Obstruction X C H g) (hp : AllHigh X P)
    (hr : ∀ a, ρ (tail a) < ρ (head a))
    (ho : ∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b)
    (hv : tail g ∈ I.source :: P.arcs.map head) :
    ∃ q : DirectedPath tail head I.source (head g),
      Supported (trim X C H g) q ∧
      BluePrefix.Protects (trim X C H g) I.d2 I.d3 (I.d2-I.d3) q ∧
      q.flow g = 1 ∧ ∀ a, a ≠ g → q.flow a =
        if ρ (tail a) < ρ (tail g) then P.flow a else 0 := by
  exact Ahead.prepare h (hp.ahead h.toSplit) hr ho hv

theorem first_after (h : Obstruction X C H g) (hp : AllHigh X P)
    (hr : ∀ a, ρ (tail a) < ρ (head a))
    (ho : ∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b)
    (hv : tail g ∈ I.source :: P.arcs.map head) :
    ∃ k, P.flow k = 1 ∧ ρ (tail g) ≤ ρ (tail k) ∧
      I.d2+I.d3 ≤ trim X C H g k ∧
      ∀ a, I.d2+I.d3 ≤ X.aggregate a → ρ (tail g) ≤ ρ (tail a) →
        ρ (tail k) ≤ ρ (tail a) := by
  obtain ⟨k,ha,hb,hc,hd⟩ := Ahead.first_after h (hp.ahead h.toSplit) hr ho hv
  exact ⟨k,ha,hb,hc,fun e he => hd e (hp.2 e he) he⟩

theorem bypass (h : Obstruction X C H g) (hp : AllHigh X P) :
    ∃ p, AllHigh X p ∧ tail g ∉ I.source :: p.arcs.map head := by
  obtain ⟨p,hs,hf,hm⟩ := Ahead.bypass h (hp.ahead h.toSplit)
  exact ⟨p,⟨hs,fun e he => hf e (hp.2 e he) he⟩,hm⟩

end Msverify.K3.Detour
