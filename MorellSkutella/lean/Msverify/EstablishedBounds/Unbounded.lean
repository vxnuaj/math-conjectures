/- An arbitrary multiplicative loss with a single priced arc and four
   destinations. The same graphs have free strict upper-bound routings.
   See Unbounded.md for the graph, argument and scope. -/
import Msverify.EstablishedBounds.UnboundedOptimum
import Msverify.EstablishedBounds.UnboundedWitness

namespace Msverify.Unbounded
open EstablishedBounds

theorem family (n : ℕ) : Family n := by
  refine ⟨(C1.ranked_iff_acyclic _ _).mp (dag n), distinct, off, demand_pos, input n,
    positive, price_nonneg, ?_, reference_cost n, strict_witness n, full_price⟩
  rw [largest,D]
  push_cast
  rfl

/-- Without a cost restriction the optimum is D-5. Under any nonnegative
budget strictly below D it is D+1. The free witness exceeds D only on the
lower side of P row 8. -/
theorem tradeoff (n : ℕ) (hn : 1 ≤ n) :
    Family n ∧
    (∀ p : Routes n, ∃ a, (n:ℝ) + 16 ≤ |load p a - x n a|) ∧
    (∃ p : Routes n, cost price (load p) = (n:ℝ) + 21 ∧
      ∀ a, |load p a - x n a| ≤ (n:ℝ) + 16) ∧
    (∀ p : Routes n, cost price (load p) < (n:ℝ) + 21 →
      ∃ a, (n:ℝ) + 22 ≤ |load p a - x n a|) ∧
    (∃ p : Routes n, cost price (load p) = 0 ∧
      load p (.inl 8) - x n (.inl 8) = -((n:ℝ) + 22) ∧
      ∀ a, a ≠ .inl 8 → |load p a - x n a| ≤ (n:ℝ) + 20) := by
  refine ⟨family n,unpriced_floor hn,?_,cheaper_floor,free_witness n⟩
  obtain ⟨p,hp⟩ := strict_witness n
  refine ⟨p,full_price p (fun a => ?_),hp⟩
  rw [largest,D]
  push_cast
  linarith [hp a]

/-- Explicit graph-level quantifiers follow the distinct-node convention
of equation (1). The strict witness, the free upper-bound witness and
the universal cost obstruction are on the same input. -/
theorem unbounded (r : ℝ) :
    ∃ (V A : Type) (_fv : Fintype V) (fa : Fintype A)
        (ev : DecidableEq V) (ea : DecidableEq A)
        (u v : A → V) (s : V) (t : Fin 4 → V) (d : Fin 4 → ℝ) (f c : A → ℝ) (b : A),
      letI := fa
      letI := ev
      letI := ea
      C1.Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧
      (∀ i, 0 < d i) ∧ C1.EquationOne u v s t d f ∧ (∀ a, 0 < f a) ∧
      u b = s ∧ v b = t 0 ∧ c b = 1 ∧ (∀ a, a ≠ b → c a = 0) ∧
      (∀ a, 0 ≤ c a) ∧ cost c f = 18 ∧
      (∃ p : Routing u v s t, ∀ a, |routingLoad u v d p a - f a| < C1.largest d) ∧
      (∃ p : Routing u v s t, cost c (routingLoad u v d p) = 0 ∧
        ∀ a, routingLoad u v d p a < f a + C1.largest d) ∧
      ∀ p : Routing u v s t,
        (∀ a, f a - C1.largest d ≤ routingLoad u v d p a ∧
          routingLoad u v d p a ≤ f a + C1.largest d) →
        r * cost c f < cost c (routingLoad u v d p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r*18)
  obtain ⟨dag',inj,ne,dp',feas,pos,nn,mx',ref',⟨p,hp⟩,bill⟩ := family n
  obtain ⟨q,hq,h8,rest⟩ := free_witness n
  refine ⟨Node n,Arc n,inferInstance,inferInstance,inferInstance,inferInstance,
    tail n,head n,none,sink,demand n,x n,price,.inl 22,
    dag',inj,ne,dp',feas,pos,rfl,rfl,by simp [price],fun a ha => by simp [price,ha],
    nn,ref',⟨p,fun a => ?_⟩,⟨q,hq,fun a => ?_⟩,fun z hz => ?_⟩
  · change |load p a - x n a| < C1.largest (demand n)
    linarith [hp a]
  · change load q a < x n a + C1.largest (demand n)
    by_cases h : a = .inl 8
    · subst a
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have := (abs_le.mp (rest a h)).2
    linarith
  change r * cost price (x n) < cost price (load z)
  have good (a) : |load z a - x n a| ≤ C1.largest (demand n) := by
    have e : x n a - C1.largest (demand n) ≤ load z a ∧ load z a ≤ x n a +
        C1.largest (demand n) := hz a
    rw [abs_le]
    constructor <;> linarith
  rw [ref',bill z good]
  linarith

end Msverify.Unbounded
