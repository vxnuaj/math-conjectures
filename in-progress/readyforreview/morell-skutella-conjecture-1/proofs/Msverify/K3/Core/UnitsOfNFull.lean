/-
# UnitsOfNFull.lean — Stage 3 / K13

Full graph-level formalization of the audited units-of-n theorem.  The old
`UnitsOfN.lean` proved only the tight-cut equality UN(1); this module proves
UN(1)--UN(3), including the exact residual path decomposition and the two
forced-unit consequences used by the repaired lower-side theorem.
-/
import Msverify.K3.Core.CarrierFeasibility
import Msverify.K3.Core.UnitsOfN
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

omit [Fintype V] [Fintype A] in
/-- Subtracting one `t₁` unit and one `t₂` unit from the lower supply leaves
`q-1` units from the source to `t₁`. -/
theorem lowerSupply_sub_first_second (v : V) :
    lowerSupply tail head I v -
        endpointBalance I.source (I.terminal 0) 1 v -
        endpointBalance I.source (I.terminal 1) 1 v =
      endpointBalance I.source (I.terminal 0) (I.q - 1) v := by
  classical
  unfold lowerSupply endpointBalance
  split_ifs <;> omega

/-- Exact data of the UN(3) decomposition: the designated `Q,R` units plus
`q-1` residual `t₁` paths sum arcwise to the carrier. -/
structure UnitsOfNDecomposition
    (n : A → ℤ)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1)) where
  residualPaths :
    List (DirectedPath tail head I.source (I.terminal 0))
  residual_length : residualPaths.length = Int.toNat (I.q - 1)
  carrier_eq :
    ∀ a,
      n a = Q.flow a + R.flow a +
        pathListFlow tail head residualPaths a

/-- **UN(3), decomposition clause.**  Any dominated pair `Q,R` extends to
an exact unit decomposition of the carrier. -/
theorem exists_unitsOfN_decomposition
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a) :
    Nonempty (UnitsOfNDecomposition n Q R) := by
  classical
  let residual₁ : A → ℤ := subtractPath tail head n Q
  let residual : A → ℤ := subtractPath tail head residual₁ R
  have hresidual_nonneg : ∀ a, 0 ≤ residual a := by
    intro a
    dsimp [residual, residual₁, subtractPath]
    have hqnonneg := Q.flow_nonneg a
    have hrnonneg := R.flow_nonneg a
    have hdom' := hdom a
    omega
  have hresidual_div :
      ∀ v,
        div tail head residual v =
          endpointBalance I.source (I.terminal 0) (I.q - 1) v := by
    intro v
    dsimp [residual, residual₁]
    rw [div_subtractPath, div_subtractPath, hdiv,
      lowerSupply_sub_first_second]
  have hqminus : 0 ≤ I.q - 1 := by
    have hq := I.one_le_q
    omega
  let k : ℕ := Int.toNat (I.q - 1)
  have hkcast : (k : ℤ) = I.q - 1 := by
    dsimp [k]
    exact Int.toNat_of_nonneg hqminus
  have hresidual_div_nat :
      ∀ v,
        div tail head residual v =
          endpointBalance I.source (I.terminal 0) (k : ℤ) v := by
    intro v
    rw [hkcast]
    exact hresidual_div v
  obtain ⟨paths, hlength, hpaths⟩ :=
    exists_integral_st_path_decomposition tail head
      (I.terminal_ne_source 0) I.dag k residual
      hresidual_nonneg hresidual_div_nat
  refine ⟨
    { residualPaths := paths
      residual_length := by simpa [k] using hlength
      carrier_eq := ?_ }⟩
  intro a
  have hresidualEq :
      residual a = n a - Q.flow a - R.flow a := rfl
  rw [← hpaths a, hresidualEq]
  ring

/-- **UN(3), slot cap.**  Every dominated pair satisfies
`n_a ≤ q + 1_R(a)`. -/
theorem unitsOfN_slot_cap
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a) :
    ∀ a, n a ≤ I.q + R.flow a := by
  classical
  let D :=
    Classical.choice
      (exists_unitsOfN_decomposition n hnonneg hdiv Q R hdom)
  intro a
  have hrest :=
    pathListFlow_le_length tail head D.residualPaths a
  have hlengthInt :
      (D.residualPaths.length : ℤ) = I.q - 1 := by
    rw [D.residual_length]
    exact Int.toNat_of_nonneg (by
      have hq := I.one_le_q
      omega)
  have hqle := Q.flow_le_one a
  have hcarrier := D.carrier_eq a
  rw [hlengthInt] at hrest
  omega

/-- **UN(3), forced-unit clause.**  If the non-`R` count is full, `Q`
must use the arc. -/
theorem unitsOfN_forced_first
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a) :
    ∀ a, n a - R.flow a = I.q → Q.flow a = 1 := by
  classical
  let D :=
    Classical.choice
      (exists_unitsOfN_decomposition n hnonneg hdiv Q R hdom)
  intro a hfull
  have hrestNonneg :=
    pathListFlow_nonneg tail head D.residualPaths a
  have hrest :=
    pathListFlow_le_length tail head D.residualPaths a
  have hlengthInt :
      (D.residualPaths.length : ℤ) = I.q - 1 := by
    rw [D.residual_length]
    exact Int.toNat_of_nonneg (by
      have hq := I.one_le_q
      omega)
  have hqzeroOrOne := Q.flow_eq_zero_or_one a
  have hcarrier := D.carrier_eq a
  rw [hlengthInt] at hrest
  rcases hqzeroOrOne with hzero | hone
  · exfalso
    omega
  · exact hone

/-- Exact entering sum of a carrier on a successor-closed set outside the
source. -/
theorem carrier_inCut_sum
    (n : A → ℤ)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S, n a) =
      (if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0) := by
  have hcross := crossing_identity tail head n S
  have hout : outCut tail head S = ∅ := hclosed
  have hb :=
    lowerSupply_sum_of_source_not_mem
      (tail := tail) (head := head) (I := I) S hs
  rw [hout] at hcross
  simp only [Finset.sum_empty, zero_sub] at hcross
  have hsumdiv :
      (∑ v ∈ S, div tail head n v) =
        ∑ v ∈ S, lowerSupply tail head I v := by
    apply Finset.sum_congr rfl
    intro v _
    exact hdiv v
  rw [hsumdiv, hb] at hcross
  omega

/-- **UN(2), class-A feasibility inequality.** -/
theorem unitsOfN_max_inCut_le
    (n lo : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hlo : ∀ a, lo a ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S) :
    (∑ a ∈ inCut tail head S,
        max (lo a) (Q.flow a + R.flow a)) ≤
      (if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0) := by
  calc
    (∑ a ∈ inCut tail head S,
        max (lo a) (Q.flow a + R.flow a)) ≤
        ∑ a ∈ inCut tail head S, n a := by
      apply Finset.sum_le_sum
      intro a _
      exact max_le (hlo a) (hdom a)
    _ = (if I.terminal 0 ∈ S then I.q else 0) +
        (if I.terminal 1 ∈ S then 1 else 0) :=
      carrier_inCut_sum n hdiv S hclosed hs

/-- **UN(1), exact K3 wrapper.**  Equality of the entering lower-bound
sum with the terminal requirement forces arcwise equality on the cut. -/
theorem unitsOfN_tight_entry
    (n lo : A → ℤ)
    (hlo : ∀ a, lo a ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (S : Finset V)
    (hclosed : SuccessorClosed tail head S)
    (hs : I.source ∉ S)
    (htight :
      (∑ a ∈ inCut tail head S, lo a) =
        (if I.terminal 0 ∈ S then I.q else 0) +
          (if I.terminal 1 ∈ S then 1 else 0)) :
    ∀ a ∈ inCut tail head S, n a = lo a := by
  apply units_of_n_tight tail head n lo
    (lowerSupply tail head I) S hdiv hclosed hlo
  rw [lowerSupply_sum_of_source_not_mem S hs, htight]
  ring

/-- Exact data bundle for all three numbered parts of K13/UN. -/
structure UnitsOfNFullCertificate
    (n lo : A → ℤ)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1)) where
  tight_entry :
    ∀ S : Finset V,
      SuccessorClosed tail head S →
      I.source ∉ S →
      (∑ a ∈ inCut tail head S, lo a) =
          (if I.terminal 0 ∈ S then I.q else 0) +
            (if I.terminal 1 ∈ S then 1 else 0) →
      ∀ a ∈ inCut tail head S, n a = lo a
  classA :
    ∀ S : Finset V,
      SuccessorClosed tail head S →
      I.source ∉ S →
      (∑ a ∈ inCut tail head S,
          max (lo a) (Q.flow a + R.flow a)) ≤
        (if I.terminal 0 ∈ S then I.q else 0) +
          (if I.terminal 1 ∈ S then 1 else 0)
  decomposition : UnitsOfNDecomposition n Q R
  slot_cap : ∀ a, n a ≤ I.q + R.flow a
  forced_first : ∀ a, n a - R.flow a = I.q → Q.flow a = 1

/-- **K13 / UN(1)--UN(3), complete graph-level theorem.** -/
theorem unitsOfN_full
    (n lo : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hlo : ∀ a, lo a ≤ n a)
    (hdiv : ∀ v,
      div tail head n v = lowerSupply tail head I v)
    (Q : DirectedPath tail head I.source (I.terminal 0))
    (R : DirectedPath tail head I.source (I.terminal 1))
    (hdom : ∀ a, Q.flow a + R.flow a ≤ n a) :
    Nonempty (UnitsOfNFullCertificate n lo Q R) := by
  let D :=
    Classical.choice
      (exists_unitsOfN_decomposition n hnonneg hdiv Q R hdom)
  exact ⟨{
    tight_entry := fun S hclosed hs htight =>
      unitsOfN_tight_entry n lo hlo hdiv S hclosed hs htight
    classA := fun S hclosed hs =>
      unitsOfN_max_inCut_le n lo hnonneg hlo hdiv Q R hdom
        S hclosed hs
    decomposition := D
    slot_cap := unitsOfN_slot_cap n hnonneg hdiv Q R hdom
    forced_first := unitsOfN_forced_first n hnonneg hdiv Q R hdom }⟩

end Msverify
