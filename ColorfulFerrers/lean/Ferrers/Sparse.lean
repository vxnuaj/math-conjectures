import Ferrers.Upper
open Finset Matrix
noncomputable section
namespace Ferrers
variable {m : ℕ} {J : Type} [Fintype J] [LinearOrder J] (C : J → Finset (Fin m))

theorem graph_reverse (hm : 0 < (m:ℝ)) (hn : 0 < (Fintype.card J : ℝ))
    (ord : Antitone (outdegree C)) (small : ∀ a b, 2 * (C a ∪ C b).card ≤ m)
    (T : Finset J) (few : 2*T.card ≤ Fintype.card J) (empty : ∀ a ∉ T, C a = ∅) :
    Real.exp (-16 * eta C) ≤ graphR C := by
  have hc (a) : (C a).card < m := by
    have hm' : 0 < m := by exact_mod_cast hm
    have h := small a a
    rw [union_idempotent] at h
    omega
  have few' : 2 * (T.card : ℝ) ≤ Fintype.card J := by exact_mod_cast few
  let p := uniform J
  let r : ℝ := 1/Fintype.card J
  have hp (a) : 0 ≤ p a := (one_div_pos.mpr hn).le
  have sum : ∑ a, p a ≤ 1 := by
    unfold p uniform
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hn.ne']
  have hb (i) : 0 ≤ load C p i ∧ load C p i ≤ 1/2 := by
    rw [weighted_load]
    have h : outdegree C i ≤ T.card := by
      apply card_le_card
      intro a ha
      by_contra no
      have e := (mem_filter.mp ha).2
      simp [empty a no] at e
    have h' : (outdegree C i : ℝ) ≤ T.card := by exact_mod_cast h
    exact ⟨by positivity,(div_le_iff₀ hn).mpr (by linarith)⟩
  have dec : Antitone (load C p) := by
    intro i j le
    rw [weighted_load,weighted_load]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ord le) hn.le
  obtain ⟨W,hw,ht⟩ := triangular _ (uniform_psd m hm)
  have volC (a) : vol W (C a) = 1 - (C a).card/(m:ℝ) := by rw [vol,hw,uniform_det]
  have pos (a) : 0 < 1-(C a).card/(m:ℝ) :=
    sub_pos.mpr ((div_lt_one hm).mpr (by exact_mod_cast hc a))
  have fr (a) : Free W (C a) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    change vol W (C a) ≠ 0
    rw [volC]; exact (pos _).ne'
  let Q := fun a => spanP W (C a)
  let M := mix Q p
  have hq (a) : Projection (Q a) := (proj_cut W (fr a)).1
  have ps : M.PosSemidef := by
    have aux (s : Finset J) : (∑ a ∈ s, p a • Q a).PosSemidef := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty];exact .zero
      | @insert a s h ih => rw [sum_insert h];exact ((hq a).psd.smul (hp a)).add ih
    exact aux univ
  have dom : Dominates (fun i => M i i) (load C p) := by
    simp only [M,mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact flag_dominates Q p hp C hq (fun a => cols W (C a)) fr
      (fun j => proj_maps _ (fr j)) (fun _ _ _ h => ht _ _ h)
  have eq : graphR C = (1-M).det / vert C p := by
    rw [graphR,← hw,stack_factor W C fr p hp]
    simp only [volC]
    exact mul_div_mul_left _ _ (prod_pos (fun a _ => pos a)).ne'
  rw [eq]
  have total : M.trace = ∑ i, load C p i := by
    simp only [M,mix,Q,trace_sum,trace_smul,smul_eq_mul,load]
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    refine sum_congr rfl fun a _ => ?_
    rw [(proj_cut W (fr a)).2,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  let q := fun a => if a ∈ T then 2 * p a else 0
  have sq : ∑ a, q a ≤ 1 := by
    unfold q p uniform
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      ← mul_assoc,mul_one_div,div_le_one hn,mul_comm]
    exact few'
  have eq' : (2:ℝ) • M = ∑ a, q a • Q a := by
    unfold M mix
    rw [Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases e : a ∈ T
    · rw [smul_smul,show q a = 2*p a by simp [q,e]]
    have z : Q a = 0 := by unfold Q;rw [empty a e];ext;simp [spanP,proj,Matrix.mul_apply]
    rw [z,smul_zero,smul_zero,smul_zero]
  have h2 : (1-(2:ℝ) • M).PosSemidef := by
    rw [eq']
    exact avg_psd Q hq q (fun a => by unfold q;split <;> [exact mul_nonneg (by norm_num) (hp a);exact le_rfl]) sq
  refine le_trans (Real.exp_le_exp.mpr ?_) (moment_reverse M ps (avg_psd Q hq p hp sum) h2
    _ dec hb total dom)
  have le := excess_upper C W hw hm fr r (one_div_pos.mpr hn).le small
  have e : r * (r * (4 * (2 * crossings C / (m:ℝ)^2))) = 8 * eta C := by
    unfold r eta
    field_simp
    ring
  change (M*M).trace - ∑ i, load C p i ^ 2 ≤ r * (r * (4 * (2 * crossings C / (m:ℝ)^2))) at le
  rw [e] at le
  linarith only [le]
end Ferrers
