/- Existence of one C4 mixture for the floor chain. Its members need
not be final-good. See ExternalInputs/Corollary.md and Mixtures.md. -/
import Msverify.ExternalInputs.Corollary
import Msverify.K3.Historical.Mixtures

namespace Msverify.K3.Historical.Mixtures
open ExternalInputs
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

def weights (I : K3Instance tail head) : Fin 3 → ℝ := ![I.e1,I.e2,I.e3]

theorem chain_weights (I : K3Instance tail head) :
    PositiveDivisibilityChain (weights I) := by
  constructor
  · intro i
    fin_cases i
    · exact I.e1_pos
    · exact I.e2_pos
    · exact I.d3_pos
  intro i j hij
  by_cases he : i = j
  · subst i
    exact ⟨1, by simp⟩
  have pairs : ∀ i j : Fin 3, i ≤ j → i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
  rcases pairs i j hij he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨I.q, rfl⟩
  · refine ⟨I.q * I.m, ?_⟩
    change I.q * ((I.m : ℝ) * I.d3) = ((I.q * I.m : ℤ) : ℝ) * I.d3
    rw [Int.cast_mul,mul_assoc]
  · exact ⟨I.m, rfl⟩

theorem rounded_balance (X : K3FractionalFlow tail head I) :
    FractionalMultiflow tail head I.source I.terminal (weights I) X.roundedAggregate := by
  let z := fun i => weights I i / I.demand i
  have h (i) : RealSTFlow tail head I.source (I.terminal i) (weights I i)
      (fun a => z i * X.commodity i a) := by
    have hi : RealSTFlow tail head I.source (I.terminal i) (I.demand i) (X.commodity i) :=
      ⟨X.nonneg i, X.divergence i⟩
    have hz : 0 ≤ z i := div_nonneg ((chain_weights I).1 i).le (I.demand_pos i).le
    have hb := RealSTFlow.scale tail head hi hz
    rwa [show z i * I.demand i = weights I i from div_mul_cancel₀ _ (I.demand_pos i).ne'] at hb
  have hsum := realSTFlow_sum tail head h
  have heq : (fun a => ∑ i, z i * X.commodity i a) = X.roundedAggregate := by
    funext a
    rw [Fin.sum_univ_three]
    change I.e1 / I.demand 0 * X.commodity 0 a + I.e2 / I.demand 1 * X.commodity 1 a +
      I.demand 2 / I.demand 2 * X.commodity 2 a = _
    rw [div_self (I.demand_pos 2).ne',one_mul]
    unfold K3FractionalFlow.roundedAggregate K3FractionalFlow.normalized
    ring
  rwa [heq] at hsum

theorem c4_mixture (X : K3FractionalFlow tail head I) :
    ∃ p : FiniteProbability (Routing tail head I.source I.terminal),
      p.IsBarycenter (fun r a => rounded (I := I) r a) X.roundedAggregate ∧
      ∀ r, 0 < p.weight r → C4 X r := by
  have hx := rounded_balance X
  obtain ⟨p,hm,h⟩ := morellSkutellaCorollary4 tail head I.dag I.terminal_ne_source
    (chain_weights I) hx
  have load (r : Routing tail head I.source I.terminal) (a : A) :
      routingLoad tail head (weights I) r a = rounded (I := I) r a := by
    rw [routingLoad, Fin.sum_univ_three]
    rfl
  refine ⟨p, ?_, ?_⟩
  · simpa only [load] using hm
  intro r hr a
  rw [← load]
  obtain ⟨hb,hu⟩ := h r hr a
  refine ⟨(abs_lt.mp hb).1.le, LocalChain.arc_bound tail head r a (hx.1 a) ?_ ?_ hu⟩
  · exact le_trans (mul_nonneg I.e1_pos.le (by exact_mod_cast (r 0).flow_nonneg a)) (le_max_left _ _)
  · intro i hi
    have ht : weights I i * ((r i).flow a : ℝ) ≤ limit (I := I) r a := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    simpa only [hi, Int.cast_one, mul_one] using ht

end
end Msverify.K3.Historical.Mixtures
