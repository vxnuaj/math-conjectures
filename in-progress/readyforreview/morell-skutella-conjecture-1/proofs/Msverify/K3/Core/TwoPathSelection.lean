/-
# TwoPathSelection.lean — Stage 3 / K12

This is the graph-level two-path selection theorem.  Rather than treating
the auxiliary max-flow construction as a black box, the proof verifies its
four terminal-placement cut cases through an equivalent two-unit bounded
transshipment.  The resulting integral flow is decomposed with actual arc
identity, so parallel arcs are handled correctly.
-/
import Msverify.K3.Core.CarrierFeasibility
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Supply of one selected unit to each of the first two terminals. -/
def selectedPairSupply (I : K3Instance tail head) (v : V) : ℤ :=
  (if v = I.source then 2 else 0) -
    (if v = I.terminal 0 then 1 else 0) -
    if v = I.terminal 1 then 1 else 0

/-- Capacity one on the guarded set and capacity two elsewhere, always
truncated by the carrier itself. -/
def twoPathCapacity
    (n : A → ℤ) (guarded : Finset A) (a : A) : ℤ :=
  if a ∈ guarded then min (n a) 1 else min (n a) 2

omit [Fintype V] [Fintype A] in
theorem selectedPairSupply_eq_endpoint_sum (v : V) :
    selectedPairSupply (tail := tail) (head := head) I v =
      endpointBalance I.source (I.terminal 0) 1 v +
        endpointBalance I.source (I.terminal 1) 1 v := by
  unfold selectedPairSupply endpointBalance
  split_ifs <;> omega

omit [Fintype A] in
theorem selectedPairSupply_sum_on (S : Finset V) :
    (∑ v ∈ S, selectedPairSupply (tail := tail) (head := head) I v) =
      (if I.source ∈ S then 2 else 0) -
        (if I.terminal 0 ∈ S then 1 else 0) -
        if I.terminal 1 ∈ S then 1 else 0 := by
  classical
  unfold selectedPairSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']

omit [Fintype A] in
theorem lowerSupply_sum_on (S : Finset V) :
    (∑ v ∈ S, lowerSupply tail head I v) =
      (if I.source ∈ S then I.q + 1 else 0) -
        (if I.terminal 0 ∈ S then I.q else 0) -
        if I.terminal 1 ∈ S then 1 else 0 := by
  classical
  unfold lowerSupply
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']

theorem selectedPairSupply_sum_zero :
    ∑ v, selectedPairSupply (tail := tail) (head := head) I v = 0 := by
  classical
  simpa using
    (selectedPairSupply_sum_on
      (tail := tail) (head := head) (I := I) (Finset.univ : Finset V))

omit [Fintype V] in
theorem twoPathCapacity_nonneg
    (n : A → ℤ) (guarded : Finset A)
    (hnonneg : ∀ a, 0 ≤ n a) (a : A) :
    0 ≤ twoPathCapacity n guarded a := by
  have ha := hnonneg a
  unfold twoPathCapacity
  split_ifs <;> omega

omit [Fintype V] in
theorem twoPathCapacity_le
    (n : A → ℤ) (guarded : Finset A) (a : A) :
    twoPathCapacity n guarded a ≤ n a := by
  unfold twoPathCapacity
  split_ifs <;> omega

omit [Fintype V] in
theorem one_le_twoPathCapacity_of_pos
    (n : A → ℤ) (guarded : Finset A)
    {a : A} (ha : 0 < n a) :
    1 ≤ twoPathCapacity n guarded a := by
  unfold twoPathCapacity
  split_ifs <;> omega

omit [Fintype V] in
theorem twoPathCapacity_le_one_of_mem
    (n : A → ℤ) (guarded : Finset A)
    {a : A} (ha : a ∈ guarded) :
    twoPathCapacity n guarded a ≤ 1 := by
  simp [twoPathCapacity, ha]

omit [Fintype V] in
theorem twoPathCapacity_eq_two_of_not_mem
    (n : A → ℤ) (guarded : Finset A)
    {a : A} (ha : a ∉ guarded) (hn : 2 ≤ n a) :
    twoPathCapacity n guarded a = 2 := by
  simp [twoPathCapacity, ha, min_eq_right hn]

omit [Fintype V] in
theorem one_le_sum_twoPathCapacity
    (n : A → ℤ) (guarded E : Finset A)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hsum : 1 ≤ ∑ a ∈ E, n a) :
    1 ≤ ∑ a ∈ E, twoPathCapacity n guarded a := by
  have hsumPos : 0 < ∑ a ∈ E, n a := by omega
  obtain ⟨a, haE, haPos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun a _ => hnonneg a)).mp hsumPos
  have hsingle :
      twoPathCapacity n guarded a ≤
        ∑ a ∈ E, twoPathCapacity n guarded a :=
    Finset.single_le_sum
      (fun b _ => twoPathCapacity_nonneg n guarded hnonneg b) haE
  have hcap := one_le_twoPathCapacity_of_pos n guarded haPos
  omega

omit [Fintype V] in
/-- The nonconcentration argument in the fourth cut case. -/
theorem two_le_sum_twoPathCapacity
    (n : A → ℤ) (guarded E : Finset A) (q : ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hq : 1 ≤ q)
    (hguarded : ∀ a ∈ guarded, n a ≤ q)
    (hsum : q + 1 ≤ ∑ a ∈ E, n a) :
    2 ≤ ∑ a ∈ E, twoPathCapacity n guarded a := by
  by_contra hnot
  have hcapLe :
      (∑ a ∈ E, twoPathCapacity n guarded a) ≤ 1 := by
    omega
  have hsumPos : 0 < ∑ a ∈ E, n a := by omega
  obtain ⟨a, haE, haPos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun b _ => hnonneg b)).mp hsumPos
  have hcapAPos :=
    one_le_twoPathCapacity_of_pos n guarded haPos
  have hcapSplit :
      (∑ b ∈ E.erase a, twoPathCapacity n guarded b) +
          twoPathCapacity n guarded a =
        ∑ b ∈ E, twoPathCapacity n guarded b := by
    exact Finset.sum_erase_add _ _ haE
  have hcapEraseNonneg :
      0 ≤ ∑ b ∈ E.erase a, twoPathCapacity n guarded b :=
    Finset.sum_nonneg fun b _ =>
      twoPathCapacity_nonneg n guarded hnonneg b
  have hcapEraseZero :
      (∑ b ∈ E.erase a, twoPathCapacity n guarded b) = 0 := by
    omega
  have hnOther :
      ∀ b ∈ E.erase a, n b = 0 := by
    intro b hb
    have hcapSingle :
        twoPathCapacity n guarded b ≤
          ∑ x ∈ E.erase a, twoPathCapacity n guarded x :=
      Finset.single_le_sum
        (fun x _ => twoPathCapacity_nonneg n guarded hnonneg x) hb
    have hnb := hnonneg b
    by_contra hne
    have hnbPos : 0 < n b := by omega
    have hcapB :=
      one_le_twoPathCapacity_of_pos n guarded hnbPos
    omega
  have hnEraseZero :
      (∑ b ∈ E.erase a, n b) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    exact hnOther b hb
  have hnSplit :
      (∑ b ∈ E.erase a, n b) + n a = ∑ b ∈ E, n b :=
    Finset.sum_erase_add _ _ haE
  have hna : q + 1 ≤ n a := by omega
  by_cases haProtected : a ∈ guarded
  · have := hguarded a haProtected
    omega
  · have hnaTwo : 2 ≤ n a := by omega
    have hcapEq :=
      twoPathCapacity_eq_two_of_not_mem n guarded
        haProtected hnaTwo
    have hsingle :
        twoPathCapacity n guarded a ≤
          ∑ b ∈ E, twoPathCapacity n guarded b :=
      Finset.single_le_sum
        (fun b _ => twoPathCapacity_nonneg n guarded hnonneg b) haE
    omega

/-- The two selected terminal demands as a `Fin 2` family. -/
def selectedPairTerminal (I : K3Instance tail head) : Fin 2 → V :=
  Fin.cases (I.terminal 0) (fun _ => I.terminal 1)

def selectedPairDemand : Fin 2 → ℤ := fun _ => 1

@[simp] theorem selectedPairTerminal_zero :
    selectedPairTerminal I 0 = I.terminal 0 := rfl

@[simp] theorem selectedPairTerminal_one :
    selectedPairTerminal I 1 = I.terminal 1 := rfl

omit [Fintype V] [Fintype A] in
theorem selectedPairBalance (v : V) :
    intMultiflowBalance I.source
        (selectedPairTerminal I) selectedPairDemand v =
      selectedPairSupply (tail := tail) (head := head) I v := by
  unfold intMultiflowBalance
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  change
    endpointBalance I.source (I.terminal 0) 1 v +
        endpointBalance I.source (I.terminal 1) 1 v =
      selectedPairSupply (tail := tail) (head := head) I v
  exact (selectedPairSupply_eq_endpoint_sum
    (tail := tail) (head := head) (I := I) v).symm

omit [Fintype V] [Fintype A] in
theorem selectedPairSupply_sub_second (v : V) :
    selectedPairSupply (tail := tail) (head := head) I v -
        endpointBalance I.source (I.terminal 1) 1 v =
      endpointBalance I.source (I.terminal 0) 1 v := by
  rw [selectedPairSupply_eq_endpoint_sum]
  ring

/-- A capacity-feasible integral two-unit flow exists.  The proof explicitly
checks source outside, both terminals inside, each one-terminal-outside
placement, and both terminals outside. -/
theorem exists_cappedSelectedPairFlow
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v, div tail head n v = lowerSupply tail head I v)
    (guarded : Finset A)
    (hguarded : ∀ a ∈ guarded, n a ≤ I.q) :
    ∃ f : A → ℤ,
      (∀ a,
        0 ≤ f a ∧ f a ≤ twoPathCapacity n guarded a) ∧
      ∀ v,
        div tail head f v =
          selectedPairSupply (tail := tail) (head := head) I v := by
  let lower : A → ℤ := fun _ => 0
  let upper : A → ℤ := twoPathCapacity n guarded
  apply boundedTransshipment_of_cut tail head
  · intro a
    exact twoPathCapacity_nonneg n guarded hnonneg a
  · exact selectedPairSupply_sum_zero
  · intro S
    have hpair :=
      selectedPairSupply_sum_on
        (tail := tail) (head := head) (I := I) S
    have hlowerSupply :=
      lowerSupply_sum_on
        (tail := tail) (head := head) (I := I) S
    have hcross := crossing_identity tail head n S
    have hdivsum :
        (∑ v ∈ S, div tail head n v) =
          ∑ v ∈ S, lowerSupply tail head I v := by
      apply Finset.sum_congr rfl
      intro v _
      exact hdiv v
    rw [hdivsum, hlowerSupply] at hcross
    have hinNonneg :
        0 ≤ ∑ a ∈ inCut tail head S, n a :=
      Finset.sum_nonneg fun a _ => hnonneg a
    have houtCapNonneg :
        0 ≤ ∑ a ∈ outCut tail head S,
          twoPathCapacity n guarded a :=
      Finset.sum_nonneg fun a _ =>
        twoPathCapacity_nonneg n guarded hnonneg a
    simp only [Finset.sum_const_zero, zero_mul, sub_zero]
    rw [hpair]
    by_cases hs : I.source ∈ S
    · by_cases ht1 : I.terminal 0 ∈ S
      · by_cases ht2 : I.terminal 1 ∈ S
        · simp [hs, ht1, ht2]
          exact houtCapNonneg
        · have hnOut :
              1 ≤ ∑ a ∈ outCut tail head S, n a := by
            simp [hs, ht1, ht2] at hcross
            omega
          simpa [hs, ht1, ht2] using
            one_le_sum_twoPathCapacity n guarded
              (outCut tail head S) hnonneg hnOut
      · by_cases ht2 : I.terminal 1 ∈ S
        · have hnOut :
              1 ≤ ∑ a ∈ outCut tail head S, n a := by
            simp [hs, ht1, ht2] at hcross
            have hq := I.one_le_q
            omega
          simpa [hs, ht1, ht2] using
            one_le_sum_twoPathCapacity n guarded
              (outCut tail head S) hnonneg hnOut
        · have hnOut :
              I.q + 1 ≤ ∑ a ∈ outCut tail head S, n a := by
            simp [hs, ht1, ht2] at hcross
            omega
          simpa [hs, ht1, ht2] using
            two_le_sum_twoPathCapacity n guarded
              (outCut tail head S) I.q hnonneg I.one_le_q
              hguarded hnOut
    · by_cases ht1 : I.terminal 0 ∈ S <;>
        by_cases ht2 : I.terminal 1 ∈ S <;>
        simp [hs, ht1, ht2] <;> omega

/-- **K12 / TP.**  There are labelled first/second paths dominated by the
carrier which never share a guarded arc. -/
theorem twoPathSelection
    (n : A → ℤ)
    (hnonneg : ∀ a, 0 ≤ n a)
    (hdiv : ∀ v, div tail head n v = lowerSupply tail head I v)
    (guarded : Finset A)
    (hguarded : ∀ a ∈ guarded, n a ≤ I.q) :
    ∃ Q : DirectedPath tail head I.source (I.terminal 0),
      ∃ R : DirectedPath tail head I.source (I.terminal 1),
        (∀ a, Q.flow a + R.flow a ≤ n a) ∧
        ∀ a ∈ guarded, ¬ (Q.flow a = 1 ∧ R.flow a = 1) := by
  obtain ⟨f, hbound, hdivf⟩ :=
    exists_cappedSelectedPairFlow n hnonneg hdiv guarded hguarded
  have hmulti :
      IntegralMultiflow tail head I.source
        (selectedPairTerminal I) selectedPairDemand f := by
    constructor
    · intro a
      exact (hbound a).1
    · intro v
      rw [hdivf v, selectedPairBalance]
  have hpairDemandPos : ∀ i, 0 < selectedPairDemand i := by
    intro i
    simp [selectedPairDemand]
  have hpairTerminal : ∀ i, selectedPairTerminal I i ≠ I.source := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact I.terminal_ne_source 0
    · exact Fin.cases (I.terminal_ne_source 1) (fun j => Fin.elim0 j) j
  have hRexists :=
    exists_positive_directedPath tail head I.dag hpairDemandPos
      hpairTerminal hmulti (1 : Fin 2)
  have hRexists' :
      ∃ R : DirectedPath tail head I.source (I.terminal 1),
        ∀ a ∈ R.arcs, 0 < f a := by
    simpa only [selectedPairTerminal_one] using hRexists
  obtain ⟨R, hRpositive⟩ := hRexists'
  let residual : A → ℤ := subtractPath tail head f R
  have hresidualNonneg : ∀ a, 0 ≤ residual a :=
    fun a => subtractPath_nonneg tail head (fun b => (hbound b).1)
      R hRpositive a
  have hresidualDiv :
      ∀ v,
        div tail head residual v =
          endpointBalance I.source (I.terminal 0) 1 v := by
    intro v
    dsimp [residual]
    rw [div_subtractPath, hdivf, selectedPairSupply_sub_second]
  obtain ⟨Q, hQexact⟩ :=
    exists_directedPath_eq_integerUnitFlow tail head
      (I.terminal_ne_source 0) I.dag residual
      hresidualNonneg hresidualDiv
  have hsumExact : ∀ a, f a = Q.flow a + R.flow a := by
    intro a
    have hres := hQexact a
    dsimp [residual, subtractPath] at hres
    omega
  refine ⟨Q, R, ?_, ?_⟩
  · intro a
    rw [← hsumExact a]
    exact (hbound a).2.trans
      (twoPathCapacity_le n guarded a)
  · intro a ha hshare
    have hfTwo : 2 ≤ f a := by
      rw [hsumExact a, hshare.1, hshare.2]
      omega
    have hcapOne :=
      twoPathCapacity_le_one_of_mem n guarded ha
    have hfCap := (hbound a).2
    omega

end Msverify
