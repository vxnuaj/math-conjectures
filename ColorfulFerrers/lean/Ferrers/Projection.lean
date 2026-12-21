import Ferrers.Flag
open Matrix Finset
noncomputable section
namespace Ferrers
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]

def proj (V : Matrix X J ℝ) := V * (Vᴴ * V)⁻¹ * Vᴴ

structure Projection (Q : Matrix X X ℝ) : Prop where
  symm : Q.IsHermitian
  square : Q * Q = Q

theorem proj_maps (V : Matrix X J ℝ) (h : (Vᴴ * V).PosDef) : proj V * V = V := by
  unfold proj
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), Matrix.mul_one]

theorem proj_spec (V : Matrix X J ℝ) (h : (Vᴴ * V).PosDef) :
    Projection (proj V) ∧ (proj V).trace = Fintype.card J := by
  refine ⟨⟨(h.inv.posSemidef.mul_mul_conjTranspose_same V).isHermitian, ?_⟩,?_⟩
  · change proj V * (V * (Vᴴ * V)⁻¹ * Vᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_maps V h]
    rfl
  · rw [proj, trace_mul_cycle, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), trace_one]

omit [DecidableEq J] in
theorem Projection.psd {Q : Matrix X X ℝ} (h : Projection Q) : Q.PosSemidef := by
  have p := posSemidef_conjTranspose_mul_self Q
  rwa [h.symm.eq, h.square] at p

/-- An independent collection of fixed vectors supported on T forces at
least its cardinality of diagonal mass on T. -/
theorem fixed_trace {Q : Matrix X X ℝ} (h : Projection Q) (T : Finset X)
    (V : Matrix X J ℝ) (hv : (Vᴴ * V).PosDef) (fix : Q * V = V)
    (supp : ∀ x, x ∉ T → ∀ j, V x j = 0) :
    (Fintype.card J : ℝ) ≤ ∑ x ∈ T, Q x x := by
  classical
  obtain ⟨hp,ht⟩ := proj_spec V hv
  have l : Q * proj V = proj V := by
    unfold proj; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fix]
  have r := congrArg Matrix.conjTranspose l
  rw [conjTranspose_mul, hp.symm.eq, h.symm.eq] at r
  have pos : Projection (Q - proj V) := by
    refine ⟨h.symm.sub hp.symm, ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.square, hp.square, l, r, sub_self, sub_zero]
  have he : (proj V).trace = ∑ x ∈ T, proj V x x := by
    refine (sum_subset (subset_univ T) ?_).symm
    intro x _ hx
    simp [proj, Matrix.mul_apply, supp x hx]
  rw [← ht, he]
  exact sum_le_sum fun i _ => sub_nonneg.mp (pos.psd.diag_nonneg (i := i))

variable {n : ℕ}
omit [DecidableEq J] in
theorem flag_dominates (Q : J → Matrix (Fin n) (Fin n) ℝ)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (S : J → Finset (Fin n))
    (hq : ∀ j, Projection (Q j))
    (V : (j : J) → Matrix (Fin n) (S j) ℝ)
    (hv : ∀ j, ((V j)ᴴ * V j).PosDef)
    (fix : ∀ j, Q j * V j = V j)
    (tri : ∀ j i (x : S j), x.val < i → V j i x = 0) :
    Dominates (fun i => ∑ j, p j * Q j i i)
      (fun i => ∑ j, if i ∈ S j then p j else 0) := by
  intro c hc hp'
  refine weighted_prefix _ ?_ univ (fun _ _ j _ => mem_univ j) c hc (fun i _ => hp' i)
  intro T ht
  simp only [sum_sub_distrib, sub_nonneg]
  rw [sum_comm, sum_comm (s := T)]
  refine sum_le_sum fun j _ => ?_
  let U := T.filter (fun x => x ∈ S j)
  let e : U → S j := fun i => ⟨i.val,(mem_filter.mp i.property).2⟩
  let W := (V j).submatrix id e
  have hW : (Wᴴ * W).PosDef := by
    have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun y : S j => y.val) h)
    exact (hv j).submatrix inj
  have hw : Q j * W = W := by
    exact congrArg (fun M : Matrix (Fin n) (S j) ℝ => M.submatrix id e) (fix j)
  have hs : ∀ x, x ∉ T → ∀ i, W x i = 0 := by
    intro x hx i
    exact tri j x (e i) (lt_of_not_ge fun le => hx (ht _ (mem_filter.mp i.property).1 x le))
  have h := fixed_trace (hq j) T W hW hw hs
  rw [Fintype.card_coe] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_left h (hp j)
end Ferrers
