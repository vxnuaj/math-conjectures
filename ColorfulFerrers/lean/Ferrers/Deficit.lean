import Ferrers.Log
open Finset Matrix
noncomputable section
namespace Ferrers

theorem spectrum_data {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (h : M.PosSemidef) (h' : (1-M).PosSemidef) :
    ∃ (z : X → ℝ) (a : X → X → ℝ),
    (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i j, 0 ≤ a i j) ∧
    (∀ i, ∑ j, a i j = 1) ∧ (∀ j, ∑ i, a i j = 1) ∧
    (∀ i, M i i = ∑ j, a i j * z j) ∧
    (1-M).det = ∏ i, (1-z i) ∧ (M*M).trace = ∑ i, z i ^ 2 ∧ M.trace = ∑ i, z i ∧
    ((1 - (2:ℝ) • M).PosSemidef → ∀ i, z i ≤ 1/2) := by
  let z := h.isHermitian.eigenvalues
  let U := h.isHermitian.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
  have hd : M = f (diagonal z) := h.isHermitian.spectral_theorem
  have ek : f.symm (1-M) = diagonal fun i => 1-z i := by
    rw [map_sub,map_one,hd,f.symm_apply_apply,← diagonal_one,diagonal_sub]
  have ps : (f.symm (1-M)).PosSemidef := h'.conjTranspose_mul_mul_same U.val
  rw [ek,posSemidef_diagonal_iff] at ps
  have ru : U.val * U.valᴴ = 1 := U.property.2
  have cu : U.valᴴ * U.val = 1 := U.property.1
  refine ⟨z,fun i j => U.val i j ^ 2,fun j => ⟨h.eigenvalues_nonneg j,sub_nonneg.mp (ps j)⟩,
    fun i j => sq_nonneg _,?_,?_,?_,?_,?_,h.isHermitian.trace_eq_sum_eigenvalues,?_⟩
  · intro i
    simpa [Matrix.mul_apply,sq] using congrArg (fun N : Matrix X X ℝ => N i i) ru
  · intro i
    simpa [Matrix.mul_apply,sq] using congrArg (fun N : Matrix X X ℝ => N i i) cu
  · intro i
    rw [hd]
    unfold f
    rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    simp [mul_diagonal];ring
  · rw [← det_diagonal,← ek]
    unfold f
    rw [Unitary.conjStarAlgAut_symm_apply,det_mul,det_mul,mul_right_comm,← det_mul,
      U.property.1,det_one,one_mul]
  · rw [hd,← map_mul,diagonal_mul_diagonal]
    unfold f
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,U.property.1,Matrix.one_mul,trace_diagonal]
    simp only [sq]
  · intro hh i
    have p : (f.symm (1 - (2:ℝ) • M)).PosSemidef := hh.conjTranspose_mul_mul_same U.val
    rw [map_sub,map_one,map_smul,hd,f.symm_apply_apply,← diagonal_smul,
      ← diagonal_one,diagonal_sub,posSemidef_diagonal_iff] at p
    have hi : 0 ≤ 1-2*z i := p i
    linarith

theorem trace_lower {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (h : M.PosSemidef) (h' : (1-M).PosSemidef) :
    1 - (1-M).det ≤ M.trace := by
  obtain ⟨z,_,hz,_,_,_,_,ed,_,et,_⟩ := spectrum_data M h h'
  rw [ed,et]
  suffices ∀ s : Finset X, 1 - ∏ i ∈ s, (1-z i) ≤ ∑ i ∈ s, z i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have le := prod_le_one (s := s) (f := fun j => 1-z j)
      (fun j _ => sub_nonneg.mpr (hz j).2) (fun j _ => sub_le_self _ (hz j).1)
    linarith only [ih,mul_le_mul_of_nonneg_left le (hz i).1]

theorem moment_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : M.PosSemidef) (h' : (1-M).PosSemidef)
    (b : Fin n → ℝ) (ord : Antitone b) (hb : ∀ i, 0 ≤ b i ∧ b i < 1)
    (dom : Dominates (fun i => M i i) b) :
    (1-M).det / (∏ i, (1-b i)) ≤ Real.exp (-((M*M).trace - ∑ i, b i ^ 2)/2) := by
  have hp : 0 < ∏ i, (1-b i) := prod_pos fun i _ => sub_pos.mpr (hb i).2
  by_cases e : (1-M).det = 0
  · rw [e,zero_div];exact (Real.exp_pos _).le
  obtain ⟨z,a,hz,nn,rows,cols,d,ed,et,_⟩ := spectrum_data M h h'
  have pos := h'.det_nonneg.lt_of_ne (Ne.symm e)
  rw [ed] at e pos
  have z' (i) : 0 ≤ z i ∧ z i < 1 := ⟨(hz i).1,(hz i).2.lt_of_ne fun eq =>
    e (prod_eq_zero (mem_univ i) (sub_eq_zero.mpr eq.symm))⟩
  simp only [d] at dom
  have l := log_sum b z ord hb z' a nn rows cols dom
  simp only [phi,sum_sub_distrib,sum_neg_distrib,← sum_div] at l
  rw [ed,et,← Real.log_le_log_iff (div_pos pos hp) (Real.exp_pos _),Real.log_exp,
    Real.log_div pos.ne' hp.ne',Real.log_prod (fun i _ => (sub_pos.mpr (z' i).2).ne'),
    Real.log_prod (fun i _ => (sub_pos.mpr (hb i).2).ne')]
  linarith only [l]
end Ferrers
