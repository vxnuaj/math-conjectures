/-
Existence of graph leaves before imposing the B11 constraints.
See TheoremF.md for the written proof.
-/
import Msverify.EstablishedBounds.TheoremFGraph

namespace Msverify.EstablishedBounds.TheoremF

open K3Instance K3FractionalFlow
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

def firstDemand (I : K3Instance tail head) (i : Commodity3) : ℤ :=
  if i.val = 0 then I.m * I.q else if i.val = 1 then I.m else 1

theorem firstDemand_pos (I : K3Instance tail head) (i : Commodity3) :
    0 < firstDemand I i := by
  have hq : 0 < I.q := I.one_le_q
  have hm : 0 < I.m := I.one_le_m
  unfold firstDemand
  split_ifs <;> positivity

omit [Fintype A] [Fintype V] [DecidableEq A] in
theorem first_balance_eq (I : K3Instance tail head) (v : V) :
    intMultiflowBalance I.source I.terminal (firstDemand I) v =
      I.m * lowerSupply tail head I v + endpointBalance I.source (I.terminal 2) 1 v := by
  rw [intMultiflowBalance, Fin.sum_univ_three]
  simp [firstDemand, endpointBalance, lowerSupply]
  split_ifs <;> ring

theorem first_div (X : K3FractionalFlow tail head I) (v : V) :
    div tail head (fun a => X.roundedAggregate a / I.d3) v =
      (intMultiflowBalance I.source I.terminal (firstDemand I) v : ℝ) := by
  let f := fun (i : Commodity3) a => (firstDemand I i : ℝ) * X.normalized i a
  have h : (fun a => X.roundedAggregate a / I.d3) = fun a => ∑ i, f i a := by
    funext a
    simp [f, firstDemand, Fin.sum_univ_succ, roundedAggregate, e1, e2]
    rw [X.commodity_eq_demand_mul_normalized 2 a]
    have he : I.demand 2 = I.d3 := rfl
    rw [he]
    apply (div_eq_iff I.d3_pos.ne').mpr
    ring
  rw [h, div_fintype_sum tail head f, intMultiflowBalance, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [div_const_mul, X.div_normalized, realEndpointBalance_mul, mul_one]
  unfold realEndpointBalance endpointBalance
  split_ifs <;> norm_num

theorem exists_first (X : K3FractionalFlow tail head I) :
    ∃ z : A → ℤ, (∀ a, |(z a : ℝ) - X.roundedAggregate a / I.d3| < 1) ∧
      IntegralMultiflow tail head I.source I.terminal (firstDemand I) z := by
  have h₀ : ∀ a, 0 ≤ X.roundedAggregate a / I.d3 := by
    intro a
    apply div_nonneg _ I.d3_pos.le
    exact add_nonneg (add_nonneg (mul_nonneg I.e1_pos.le (X.normalized_nonneg 0 a))
      (mul_nonneg I.e2_pos.le (X.normalized_nonneg 1 a))) (X.nonneg 2 a)
  obtain ⟨z, hb, hz⟩ := exists_integral_floor_ceil_flow tail head h₀
    (first_div X) (intMultiflowBalance_sum I.source I.terminal (firstDemand I))
  exact ⟨z, fun a => (unit_box_iff _ _).mpr (hb a),
    fun a => (Int.floor_nonneg.mpr (h₀ a)).trans (hb a).1, hz⟩

theorem exists_second (z : A → ℤ)
    (hz : IntegralMultiflow tail head I.source I.terminal (firstDemand I) z)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hp : ∀ a, P.flow a ≤ z a) :
    ∃ g : A → ℤ, (∀ a, |I.m * g a - (z a - P.flow a)| < I.m) ∧
      (∀ a, 0 ≤ g a) ∧ (∀ v, div tail head g v = lowerSupply tail head I v) := by
  let r := subtractPath tail head z P
  let x := fun a => (r a : ℝ) / I.m
  have hm : 0 < I.m := I.one_le_m
  have hm' : (0 : ℝ) < I.m := by exact_mod_cast hm
  have h₀ : ∀ a, 0 ≤ x a := by
    intro a
    have hn : 0 ≤ r a := sub_nonneg.mpr (hp a)
    exact div_nonneg (by exact_mod_cast hn) hm'.le
  have hx : ∀ v, div tail head x v = (lowerSupply tail head I v : ℝ) := by
    intro v
    have h : x = fun a => (I.m : ℝ)⁻¹ * (r a : ℝ) := by
      funext a
      rw [mul_comm]
      exact div_eq_mul_inv _ _
    rw [h, div_const_mul, div_intCast]
    unfold r
    rw [div_subtractPath, hz.2, first_balance_eq, add_sub_cancel_right, Int.cast_mul]
    field_simp
  obtain ⟨g, hb, hg⟩ := exists_integral_floor_ceil_flow tail head h₀ hx lowerSupply_sum_zero
  exact ⟨g, fun a => (second_box_iff hm _ _).mpr (hb a),
    fun a => (Int.floor_nonneg.mpr (h₀ a)).trans (hb a).1, hg⟩

theorem peel_pair (g : A → ℤ) (hg : ∀ a, 0 ≤ g a)
    (hdiv : ∀ v, div tail head g v = lowerSupply tail head I v) :
    ∃ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1)),
      ∀ a, Q.flow a + R.flow a ≤ g a := by
  let t := fun i : Fin 2 => I.terminal i.castSucc
  let d := fun i : Fin 2 => if i.val = 0 then I.q else (1 : ℤ)
  have hq : 0 < I.q := I.one_le_q
  have hd : ∀ i, 0 < d i := by intro i; unfold d; split_ifs <;> positivity
  have h : IntegralMultiflow tail head I.source t d g := by
    refine ⟨hg, fun v => ?_⟩
    rw [hdiv]
    rw [intMultiflowBalance, Fin.sum_univ_two]
    simp [t, d, lowerSupply, endpointBalance]
    split_ifs <;> omega
  obtain ⟨R,hR⟩ := exists_positive_directedPath tail head I.dag hd
    (fun i => I.terminal_ne_source i.castSucc) h (1 : Fin 2)
  let y := subtractPath tail head g R
  have hres : IntegralMultiflow tail head I.source
      (fun _ : Unit => I.terminal 0) (fun _ => I.q) y := by
    refine ⟨subtractPath_nonneg tail head hg R hR, fun v => ?_⟩
    unfold y
    rw [div_subtractPath, hdiv]
    simp [intMultiflowBalance, lowerSupply, endpointBalance]
    split_ifs <;> omega
  obtain ⟨Q,hQ⟩ := exists_positive_directedPath tail head I.dag
    (fun _ => hq) (fun _ => I.terminal_ne_source 0) hres ()
  refine ⟨Q, R, fun a => ?_⟩
  have hh := subtractPath_nonneg tail head hres.1 Q hQ a
  exact le_sub_iff_add_le.mp (sub_nonneg.mp hh)

/-- Every feasible first-stage grid point can be extended to a leaf.
This gives no simultaneous control of the mixed windows. -/
theorem extend_first (X : K3FractionalFlow tail head I)
    (z : A → ℤ) (hbox : ∀ a, |(z a : ℝ) - X.roundedAggregate a / I.d3| < 1)
    (hz : IntegralMultiflow tail head I.source I.terminal (firstDemand I) z) :
    ∃ L : GraphLeaf X, L.z = z := by
  obtain ⟨P,hP⟩ := exists_positive_directedPath tail head I.dag (firstDemand_pos I)
    I.terminal_ne_source hz 2
  have hp (a) : P.flow a ≤ z a :=
    sub_nonneg.mp (subtractPath_nonneg tail head hz.1 P hP a)
  obtain ⟨g,hb,hg,hdiv⟩ := exists_second z hz P hp
  obtain ⟨Q,R,hQR⟩ := peel_pair g hg hdiv
  let r : Routing tail head I.source I.terminal :=
    Fin.cases Q (Fin.cases R (Fin.cases P (fun i => Fin.elim0 i)))
  exact ⟨{
    route := r
    z := z
    g := g
    first := hbox
    first_balance := fun v => (hz.2 v).trans (first_balance_eq I v)
    peel₃ := hp
    second := hb
    second_balance := hdiv
    peel₁₂ := hQR }, rfl⟩

theorem leaf_exists (X : K3FractionalFlow tail head I) : Nonempty (GraphLeaf X) := by
  obtain ⟨z, hb, hz⟩ := exists_first X
  obtain ⟨L, _⟩ := extend_first X z hb hz
  exact ⟨L⟩

/-- The stronger first-stage condition by itself guarantees a good
routing because every such first-stage choice extends. -/
theorem good_of_first_grid (X : K3FractionalFlow tail head I)
    (z : A → ℤ) (hbox : ∀ a, |(z a : ℝ) - X.roundedAggregate a / I.d3| < 1)
    (hz : IntegralMultiflow tail head I.source I.terminal (firstDemand I) z)
    (h : ∀ a, X.lowerWindow a - I.d3 ≤ (z a : ℝ) * I.d3 - X.roundedAggregate a ∧
      (z a : ℝ) * I.d3 - X.roundedAggregate a ≤ I.d3 - X.upperWindow a) :
    ∃ L : GraphLeaf X, L.z = z ∧ FinalGood tail head X L.route := by
  obtain ⟨L, hl⟩ := extend_first X z hbox hz
  refine ⟨L, hl, L.finalGood_of_first ?_⟩
  unfold GraphLeaf.α
  rw [hl]
  exact h

/-- In the divisible case the window adjustments both vanish. -/
theorem coupled_of_zero_residual {X : K3FractionalFlow tail head I}
    (L : GraphLeaf X) (h : I.rho2 = 0) : L.Coupled := by
  intro a
  have hw : (L.data a).w ≤ 0 := by
    have hh := (L.data a).w_le
    change (L.data a).w ≤ I.rho2 * (1 - X.normalized 1 a) at hh
    simpa [h] using hh
  have he : (L.data a).ell ≤ 0 := by
    have hh := (L.data a).ell_le
    change (L.data a).ell ≤ I.rho2 * X.normalized 1 a at hh
    simpa [h] using hh
  constructor
  · intro _ _
    change (L.data a).σ ≤ (L.data a).e2 - (L.data a).w
    linarith [(L.data a).sigma_upper]
  · intro _
    change (L.data a).ell - (L.data a).e2 ≤ (L.data a).σ
    linarith [(L.data a).sigma_lower]

/-- For B11a it suffices to solve the strict open regime. -/
theorem coupledFeasibility_iff_open :
    CoupledFeasibility ↔
      ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
        (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
        I.OpenRegime → ∃ L : GraphLeaf X, L.Coupled := by
  constructor
  · intro h V A _ _ _ _ tail head I X _
    exact h V A tail head I X
  · intro h V A _ _ _ _ tail head I X
    by_cases ho : I.OpenRegime
    · exact h V A tail head I X ho
    · obtain ⟨L⟩ := leaf_exists X
      exact ⟨L, coupled_of_zero_residual L (le_antisymm (le_of_not_gt ho) I.rho2_nonneg)⟩

end
end Msverify.EstablishedBounds.TheoremF
