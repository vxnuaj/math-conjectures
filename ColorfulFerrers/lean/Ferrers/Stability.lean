import Ferrers.Cross
open Finset Matrix
noncomputable section
namespace Ferrers
variable {m : ℕ} {J : Type} [Fintype J] [LinearOrder J] (C : J → Finset (Fin m))
def uniform (J : Type) [Fintype J] := fun _ : J => 1 / (Fintype.card J : ℝ)
def graphR := (stack (uniform J) C (uniformG m)).det /
  ((∏ a, (1-(C a).card/(m:ℝ))) * vert C (uniform J))
def eta := crossings C / ((m:ℝ)^2 * (Fintype.card J : ℝ)^2)
def edits (D : J → Finset (Fin m)) :=
  ∑ a, (((C a \ D a).card : ℝ) + (D a \ C a).card)
def nested (D : J → Finset (Fin m)) := ∀ a b, D a ⊆ D b ∨ D b ⊆ D a

omit [LinearOrder J] in
theorem sort_columns (ord : Antitone (outdegree C)) :
    ∃ D, nested D ∧ (edits C D)^3 ≤ 64 * m * Fintype.card J * crossings C := by
  let B := fun a => (C a)ᶜ
  have deg (i) : (outdegree B i) + (outdegree C i) = Fintype.card J := by
    simp only [B,outdegree,mem_compl]
    rw [add_comm,card_filter_add_card_filter_not,card_univ]
  have mon : Monotone (outdegree B) := by
    intro i j le
    have a := deg i
    have b := deg j
    have r := ord le
    omega
  let D := fun a => univ.filter fun i : Fin m => i.val < (C a).card
  refine ⟨D,?_,?_⟩
  · intro a b
    rcases le_total (C a).card (C b).card with l|r
    · exact Or.inl (fun i h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 l⟩)
    exact Or.inr (fun i h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 r⟩)
  have e : edits C D = 2 * moves B := by
    unfold edits moves
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have l : C a \ D a = wrongZeros (B a) := by ext; simp [D,wrongZeros,B]
    have r : D a \ C a = wrongOnes (B a) := by ext; simp [D,wrongOnes,B,and_comm]
    rw [l,r,wrong_eq,two_mul]
  rw [e,← crossing_compl C]
  exact cubic B mon

omit [LinearOrder J] in
theorem weighted_load (i : Fin m) :
    load C (uniform J) i = outdegree C i / (Fintype.card J : ℝ) := by
  unfold load uniform
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  rfl

theorem graph_bound (hm : 0 < (m:ℝ)) (hn : 0 < (Fintype.card J : ℝ))
    (ord : Antitone (outdegree C)) (hc : ∀ a, (C a).card < m)
    (hr : ∀ i, outdegree C i < Fintype.card J) :
    graphR C ≤ Real.exp (-eta C) := by
  let p := uniform J
  let r : ℝ := 1/Fintype.card J
  have hp (a) : 0 ≤ p a := (one_div_pos.mpr hn).le
  have sum : ∑ a, p a ≤ 1 := by
    unfold p uniform
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hn.ne']
  have hb (i) : 0 ≤ load C p i ∧ load C p i < 1 := by
    rw [weighted_load]
    exact ⟨by positivity,(div_lt_one hn).mpr (by exact_mod_cast hr i)⟩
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
  refine (moment_bound M ps (avg_psd Q hq p hp sum) _ dec hb dom).trans (Real.exp_le_exp.mpr ?_)
  have le := graph_excess C W hw hm fr r (one_div_pos.mpr hn).le
  have e : r * (r * (2 * crossings C / (m:ℝ)^2)) = 2 * eta C := by
    unfold r eta
    field_simp
  change r * (r * (2 * crossings C / (m:ℝ)^2)) ≤ (M*M).trace - ∑ i, load C p i ^ 2 at le
  rw [e] at le
  linarith only [le]

theorem stability (hm : 0 < (m:ℝ)) (hn : 0 < (Fintype.card J : ℝ))
    (ord : Antitone (outdegree C)) (hc : ∀ a, (C a).card < m)
    (hr : ∀ i, outdegree C i < Fintype.card J) :
    graphR C ≤ Real.exp (-eta C) ∧ ∃ D, nested D ∧
      Real.exp (-eta C) ≤ Real.exp (-((edits C D / (m * (Fintype.card J : ℝ)) / 4)^3)) := by
  obtain ⟨D,hd,h⟩ := sort_columns C ord
  refine ⟨graph_bound C hm hn ord hc hr,D,hd,Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  unfold eta
  field_simp
  linarith only [h]
end Ferrers
