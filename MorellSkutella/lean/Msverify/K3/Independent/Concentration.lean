/- A positive, balanced three-demand DAG where no good routing can
concentrate all tokens on the distinguished source arc. See Concentration.md. -/
import Msverify.Question

namespace Msverify.K3.Independent.Concentration

open C1

abbrev V := Fin 11
abbrev A := Fin 15
-- Vertices in order are s, v, e₁, e₂, u₁, u₂, w₁, w₂, t₁, t₂, t₃.
def tail : A → V := ![0, 0,1,2,2,4,6,6, 0,1,3,3,5,7,7]
def head : A → V := ![1, 4,2,4,9,6,8,10, 5,3,5,8,7,9,10]
def t : Fin 3 → V := ![8,9,10]
def d : Fin 3 → ℤ := ![11,11,8]
def x : A → ℤ := ![20, 5,10,7,3,12,8,4, 5,10,7,3,12,8,4]

noncomputable def D (i : Fin 3) : ℝ := d i
noncomputable def X (a : A) : ℝ := x a

abbrev Paths := Routing tail head 0 t

theorem distinct : Function.Injective t :=
  fun i j => (show ∀ i j, t i = t j → i = j by decide) i j

theorem maximum : largest D = 11 := by
  have hs : Antitone D := by
    intro i j hij
    unfold D
    exact_mod_cast (show ∀ i j, i ≤ j → d j ≤ d i by decide) i j hij
  rw [largest_eq_of_sorted hs]
  change ((11 : ℤ) : ℝ) = 11
  norm_num

theorem cast_balance (w : V) :
    (intMultiflowBalance 0 t d w : ℝ) = multiflowBalance 0 t D w := by
  simp [intMultiflowBalance, multiflowBalance, endpointBalance, realEndpointBalance, D]

theorem input : EquationOne tail head 0 t D X := by
  apply (equationOne_iff distinct (by decide)).mpr
  constructor
  · intro a
    unfold X
    exact_mod_cast (show ∀ a, 0 ≤ x a by decide) a
  · intro w
    unfold X
    rw [div_intCast, ← cast_balance]
    exact congrArg (Int.cast (R := ℝ))
      ((show ∀ v, div tail head x v = intMultiflowBalance 0 t d v by decide +kernel) w)

def routing : Paths
  | 0 => ⟨[0,2,3,5,6], by decide, by decide, rfl, rfl, by decide, by decide⟩
  | 1 => ⟨[0,9,10,12,13], by decide, by decide, rfl, rfl, by decide, by decide⟩
  | 2 => ⟨[1,5,7], by decide, by decide, rfl, rfl, by decide, by decide⟩

def light : DirectedPath tail head 0 (t 2) :=
  ⟨[0,2,3,5,7], by decide, by decide, rfl, rfl, by decide, by decide⟩

theorem good : Good tail head 0 t D X := by
  refine ⟨routing, fun a => ?_⟩
  rw [maximum]
  unfold D X
  rw [← cast_intRoutingLoad]
  exact_mod_cast (show ∀ a, x a - 11 ≤ intRoutingLoad tail head d routing a ∧
    intRoutingLoad tail head d routing a ≤ x a + 11 by decide +kernel) a

theorem loads (p : Paths) (a : A) :
    let y := intRoutingLoad tail head d p a
    0 ≤ y ∧ (y = 0 ∨ y = 8 ∨ y = 11 ∨ y = 19 ∨ y = 22 ∨ y = 30) := by
  simp only [intRoutingLoad, Fin.sum_univ_three]
  change let y := 11 * (p 0).flow a + 11 * (p 1).flow a + 8 * (p 2).flow a
         0 ≤ y ∧ (y = 0 ∨ y = 8 ∨ y = 11 ∨ y = 19 ∨ y = 22 ∨ y = 30)
  have h₁ := (p 0).flow_eq_zero_or_one a
  have h₂ := (p 1).flow_eq_zero_or_one a
  have h₃ := (p 2).flow_eq_zero_or_one a
  omega

theorem balances (p : Paths) (v : V) :
    div tail head (intRoutingLoad tail head d p) v = intMultiflowBalance 0 t d v := by
  apply Int.cast_injective (α := ℝ)
  rw [← div_intCast, cast_balance]
  simp_rw [cast_intRoutingLoad]
  exact div_routingLoad tail head D p v

theorem bound (p : Paths)
    (h : ∀ a, x a - 11 ≤ intRoutingLoad tail head d p a ∧
      intRoutingLoad tail head d p a ≤ x a + 11) :
    intRoutingLoad tail head d p 0 ≠ 30 := by
  intro hall
  have s := balances p 0
  have v := balances p 1
  have e₁ := balances p 2
  have e₂ := balances p 3
  have u₁ := balances p 4
  have u₂ := balances p 5
  have w₁ := balances p 6
  have w₂ := balances p 7
  have t₁ := balances p 8
  have t₂ := balances p 9
  have oo : ∀ w : V, Finset.univ.filter (fun a => tail a = w) =
      (![ {0,1,8}, {2,9}, {3,4}, {10,11}, {5}, {12}, {6,7}, {13,14}, ∅, ∅, ∅ ] :
        V → Finset A) w := by decide +kernel
  have ii : ∀ w : V, Finset.univ.filter (fun a => head a = w) =
      (![ ∅, {0}, {2}, {9}, {1,3}, {8,10}, {5}, {12}, {6,11}, {4,13}, {7,14} ] :
        V → Finset A) w := by decide +kernel
  have bb : ∀ w : V, intMultiflowBalance 0 t d w =
      (![30,0,0,0,0,0,0,0,-11,-11,-8] : V → ℤ) w := by decide +kernel
  simp +decide [div, oo, ii, bb, Finset.sum_insert, Matrix.cons_val] at s v e₁ e₂ u₁ u₂ w₁ w₂ t₁ t₂
  let y := intRoutingLoad tail head d p
  have exits (a b : A) (he : -y a + -y b = -11) : y a = 0 ∨ y a = 11 := by
    have ha := loads p a
    have hb := loads p b
    unfold y at *
    omega
  have cross₁ := exits 11 6 t₁
  have cross₂ : y 4 = 0 ∨ y 4 = 11 := exits 4 13 (by rw [add_comm]; exact t₂)
  have direct₁ := (loads p 1).1
  have direct₂ := (loads p 8).1
  have light₁ := (loads p 7).1
  have light₂ := (loads p 14).1
  have trunk₁ : 1 ≤ y 5 := (h 5).1
  have trunk₂ : 1 ≤ y 12 := (h 12).1
  have feeder₁ : y 3 ≤ 18 := (h 3).2
  have feeder₂ : y 10 ≤ 18 := (h 10).2
  have branch₁ : y 2 ≤ 21 := (h 2).2
  have branch₂ : y 9 ≤ 21 := (h 9).2
  have first := (loads p 2).2
  unfold y at *
  omega

/-- Even with positive mass everywhere, all three destinations accessible
through the arc, and an unrestricted good routing, concentration can fail. -/
theorem witness :
    Acyclic tail head ∧ Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
    (∀ i, 0 < D i) ∧ D 0 = D 1 ∧ D 2 < D 0 ∧ EquationOne tail head 0 t D X ∧
    (∀ a, 0 < X a) ∧ tail 0 = 0 ∧ D 0 + D 2 < X 0 ∧
    X 1 + X 8 < D 0 ∧ (∀ i, ∃ p : DirectedPath tail head 0 (t i), 0 ∈ p.arcs) ∧
    Good tail head 0 t D X ∧
    ¬ ∃ p : Paths, (∀ i, 0 ∈ (p i).arcs) ∧ ∀ a,
      X a - largest D ≤ routingLoad tail head D p a ∧
      routingLoad tail head D p a ≤ X a + largest D := by
  refine ⟨(ranked_iff_acyclic tail head).mp ⟨Fin.val, by decide⟩, distinct, by decide,
    ?_, rfl, ?_, input, ?_, rfl, ?_, ?_, ?_, good, ?_⟩
  · intro i
    unfold D
    exact_mod_cast (show ∀ i, 0 < d i by decide) i
  · unfold D
    exact_mod_cast (show d 2 < d 0 by decide)
  · intro a
    unfold X
    exact_mod_cast (show ∀ a, 0 < x a by decide) a
  · unfold X D
    exact_mod_cast (show d 0 + d 2 < x 0 by decide)
  · unfold X D
    exact_mod_cast (show x 1 + x 8 < d 0 by decide)
  · intro i
    fin_cases i
    · exact ⟨routing 0, by decide⟩
    · exact ⟨routing 1, by decide⟩
    · exact ⟨light, by decide⟩
  · rintro ⟨p, hp, h⟩
    apply bound p
    · intro a
      specialize h a
      rw [maximum] at h
      unfold X D at h
      rw [← cast_intRoutingLoad] at h
      exact_mod_cast h
    · have hp' (i) := ((p i).flow_eq_one_iff_mem 0).mpr (hp i)
      rw [intRoutingLoad, Fin.sum_univ_three, hp', hp', hp']
      decide

end Msverify.K3.Independent.Concentration
