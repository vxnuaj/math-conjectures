/- Unit decomposition for a supplied carrier and any designated third unit. -/
import Msverify.K3.Core.NearSupply
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify.K3.Caps

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

theorem ordinary_units (n : A → ℤ) (hn : ∀ a, 0 ≤ n a)
    (hd : ∀ v, div tail head n v = lowerSupply tail head I v) :
    ∃ (Q : List (DirectedPath tail head I.source (I.terminal 0)))
      (R : DirectedPath tail head I.source (I.terminal 1)),
      (Q.length : ℤ) = I.q ∧ ∀ a, n a = pathListFlow tail head Q a + R.flow a := by
  let t : Fin 2 → V := ![I.terminal 0, I.terminal 1]
  let d : Fin 2 → ℤ := ![I.q,1]
  have hpos (i) : 0 < d i := by
    fin_cases i
    · exact I.one_le_q
    · exact zero_lt_one
  have haway (i) : t i ≠ I.source := by
    fin_cases i
    · exact I.terminal_ne_source 0
    · exact I.terminal_ne_source 1
  have hflow : IntegralMultiflow tail head I.source t d n := by
    refine ⟨hn,fun v => ?_⟩
    rw [hd]
    simp [intMultiflowBalance,Fin.sum_univ_two,lowerSupply,t,d,endpointBalance]
    split_ifs <;> omega
  obtain ⟨R,hR⟩ := exists_positive_directedPath tail head I.dag hpos haway hflow 1
  have hq : (I.q.toNat : ℤ) = I.q := Int.toNat_of_nonneg (by linarith [I.one_le_q])
  have hrest (v) : div tail head (subtractPath tail head n R) v =
      endpointBalance I.source (I.terminal 0) (I.q.toNat : ℤ) v := by
    rw [div_subtractPath,hd,hq]
    simp [lowerSupply,endpointBalance,t]
    split_ifs <;> omega
  obtain ⟨Q,hQ,he⟩ := exists_integral_st_path_decomposition tail head
    (I.terminal_ne_source 0) I.dag I.q.toNat _ (subtractPath_nonneg tail head hn R hR) hrest
  refine ⟨Q,R,by rw [hQ,hq],fun a => ?_⟩
  rw [← he]
  exact (sub_add_cancel (n a) (R.flow a)).symm

variable (X : K3FractionalFlow tail head I)

def Units (N : A → ℤ) (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  ∃ (Q : List (DirectedPath tail head I.source (I.terminal 0)))
    (R : DirectedPath tail head I.source (I.terminal 1)),
    (Q.length : ℤ) = I.q ∧ ∀ a, N a = pathListFlow tail head Q a + R.flow a + P.flow a

theorem given_third (hm : I.m = 1) (N : A → ℤ)
    (hl : ∀ a, X.undiscountedLower a ≤ N a)
    (hd : ∀ v, div tail head N v = absorbedSupply tail head I v)
    (P : DirectedPath tail head I.source (I.terminal 2)) (hp : ∀ a ∈ P.arcs, 0 < N a) :
    Units (I := I) N P ∧
      ∃ W : AbsorbedCarrierWitness X, W.absorbed = N ∧ W.thirdPath = P := by
  have hn (a) := (X.undiscountedLower_nonneg a).trans (hl a)
  let n := subtractPath tail head N P
  have hnr : ∀ a, 0 ≤ n a := subtractPath_nonneg tail head hn P hp
  have hdr (v) : div tail head n v = lowerSupply tail head I v := by
    unfold n
    rw [div_subtractPath,hd,absorbedSupply_sub_third]
  obtain ⟨Q,R,hQ,he⟩ := ordinary_units n hnr hdr
  have hw (a) : X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) := by
    have h := undiscountedLower_mul_c_ge X hl a
    have hc : I.e3 = I.c := by simp [K3Instance.c,K3Instance.e2,K3Instance.e3,hm]
    unfold n subtractPath
    rw [Int.cast_sub,hc]
    linarith
  refine ⟨⟨Q,R,hQ,fun a => ?_⟩,⟨N,hn,hl,hd,P,hp,n,rfl,hnr,hdr,hw⟩,rfl,rfl⟩
  rw [← he]
  exact (sub_add_cancel (N a) (P.flow a)).symm

/-- K02(b). No cap, support hypothesis or special choice of carrier. -/
theorem every_absorbed (hm : I.m = 1) (N : A → ℤ)
    (hl : ∀ a, X.undiscountedLower a ≤ N a)
    (hd : ∀ v, div tail head N v = absorbedSupply tail head I v) :
    ∃ W : AbsorbedCarrierWitness X, W.absorbed = N ∧ Units (I := I) N W.thirdPath := by
  have hflow : IntegralMultiflow tail head I.source I.terminal (absorbedUnitDemand I) N :=
    ⟨fun a => (X.undiscountedLower_nonneg a).trans (hl a),
      fun v => (hd v).trans (absorbedSupply_eq_intMultiflowBalance _)⟩
  obtain ⟨P,hP⟩ := exists_positive_directedPath tail head I.dag
    (absorbedUnitDemand_pos (I := I)) I.terminal_ne_source hflow 2
  obtain ⟨hu,W,hN,he⟩ := given_third X hm N hl hd P hP
  exact ⟨W,hN,he.symm ▸ hu⟩

/-- K11's stronger intermediate threshold for a third unit with
at least one other unit. -/
theorem mixed_threshold (a : A) (n : ℤ) (hn : 1 ≤ n)
    (hu : I.c * n + I.e3 - X.roundedAggregate a ≤ I.c - X.upperWindow a) :
    I.d3 + I.rho2 ≤ X.aggregate a := by
  have hc : I.c ≤ I.c * n :=
    le_mul_of_one_le_right I.e2_pos.le (by exact_mod_cast hn)
  change I.e3 + I.rho2 ≤ _
  linarith [X.windows.upper_compensation a, X.windows.load_difference a]


end Msverify.K3.Caps
