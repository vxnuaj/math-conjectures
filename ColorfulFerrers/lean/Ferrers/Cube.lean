import Ferrers.AllSlices
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I]
  (q : I → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1)
  (C : Finset (I → Bool))

def cubeLaw (q : I → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1) : Law (fun _ : I => Bool) where
  p := fun i _ => q i / (1 + q i)
  pos := fun i _ => div_pos (hq i).1 (by linarith [(hq i).1])
  total := by
    intro i
    rw [Fintype.sum_bool,← add_div,div_le_one (by linarith [(hq i).1])]
    linarith [(hq i).2]

def edgeCount (C : Finset (I → Bool)) (i : I) :=
  ((grid (fun _ : I => false) (univ.erase i)).filter fun x =>
    update x i false ∈ C ∧ update x i true ∈ C).card

def edgeProd (q : I → ℝ) (C : Finset (I → Bool)) :=
  ∏ i, (1-q i ^ 2) ^ edgeCount C i

def cubeMat (q : I → ℝ) (C : Finset (I → Bool)) : Matrix C C ℝ :=
  Matrix.of fun a b => ∏ i, if a.val i = b.val i then 1 else q i

def bitSign (b : Bool) : ℝ := if b then -1 else 1
def scaleC (q : I → ℝ) (C : Finset (I → Bool)) := (∏ i, (1+q i))^C.card

include hq
omit [Fintype I] [DecidableEq I] in
theorem cube_rates : Rates (cubeLaw q hq) (fun i => q i ^ 2) := by
  intro i
  have l := (hq i).1
  have r := (hq i).2
  refine ⟨by positivity, by nlinarith,?_⟩
  intro a b _
  have pos : 0 < 1 + q i := by linarith
  have e : 1 - q i / (1+q i) = 1/(1+q i) := by field_simp;ring
  simp only [Law.odds,cubeLaw,e]
  apply le_of_eq
  field_simp

theorem cube_det :
    scaleC q C * minor (cubeLaw q hq) (fun _ => false) univ (fun x => x ∈ C) =
      (cubeMat q C).det := by
  let w := cubeLaw q hq
  let d (x : C) := ∏ i, bitSign (x.val i)
  let M := w.gram univ (fun x : C => x.val)
  have el (i) (a b : Bool) :
      bitSign a * ((1+q i)*w.entry i a b) * bitSign b = if a = b then 1 else q i := by
    have pos : 0 < 1 + q i := by linarith [(hq i).1]
    have hn : 0 ≤ q i / (1+q i) := (w.pos i a).le
    cases a <;> cases b <;>
      simp [bitSign,w,Law.entry,cubeLaw,← sq,Real.sq_sqrt hn] <;> field_simp <;> ring
  have hm : diagonal d * ((∏ i, (1+q i)) • M) * diagonal d = cubeMat q C := by
    ext x y
    simp only [mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,d,M,Law.gram,
      of_apply,← prod_mul_distrib,el,cubeMat]
  have dd : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext x
    unfold d
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by cases x.val i <;> norm_num [bitSign]
  unfold minor
  have ec : @Finset.filter _ (fun x => x ∈ C) (fun _ => Classical.propDecidable _) univ = C := by
    ext; simp
  rw [grid_full,ec,← hm,det_mul,det_mul,mul_right_comm,
    ← det_mul,dd,det_one,one_mul,det_smul,Fintype.card_coe]
  rfl

theorem cube_lines :
    scaleC q C * Hbox (cubeLaw q hq) (fun _ => false) univ (fun x => x ∈ C) =
      edgeProd q C := by
  let o : I → Bool := fun _ => false
  let w := cubeLaw q hq
  rw [scaleC,← prod_pow,Hbox,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  let T := grid o (univ.erase i)
  let f (x : I → Bool) := if x ∈ C then 1+q i else 1
  have e : (1+q i)^C.card = ∏ x ∈ T, f (update x i true) * f (update x i false) := by
    have hh := prod_grid o (univ.erase i) i (notMem_erase _ _) f
    rw [insert_erase (mem_univ i),grid_full,Fintype.prod_bool,← prod_mul_distrib] at hh
    rw [← hh]
    simp only [f,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [e,← prod_mul_distrib,edgeCount,← prod_const,prod_filter]
  apply prod_congr rfl
  intro x _
  have pos : 0 < 1+q i := by linarith [(hq i).1]
  by_cases a : update x i true ∈ C <;> by_cases b : update x i false ∈ C <;>
    simp [lineMass,f,a,b,cubeLaw] <;> field_simp <;> ring

theorem cube_bound :
    (cubeMat q C).det ≤ edgeProd q C ∧
    ((cubeMat q C).det = edgeProd q C ↔ Ample univ (fun x => x ∈ C)) ∧
    ((cubeMat q C).det < edgeProd q C →
      (cubeMat q C).det ≤ (1 - ∏ i, q i ^ 2) * edgeProd q C) := by
  let P : Rel (fun _ : I => Bool) := fun x => x ∈ C
  let o : I → Bool := fun _ => false
  let w := cubeLaw q hq
  have he : 0 < edgeProd q C := prod_pos fun i _ => pow_pos
    (by nlinarith [(hq i).1,(hq i).2]) _
  have hs : 0 < scaleC q C := pow_pos (prod_pos fun i _ => by linarith [(hq i).1]) _
  rw [← cube_lines q hq C] at he
  have hp := pos_of_mul_pos_right he hs.le
  have sup : Supported univ P := fun x y h => by
    rw [show x = y from funext fun i => h i (mem_univ _)]
  rw [← cube_det q hq C,← cube_lines q hq C]
  refine ⟨mul_le_mul_of_nonneg_left (kernel_bound _ _ _ _) hs.le,?_⟩
  rcases from_slices _ _ _ (all_slices w o _ (cube_rates q hq)) (fun i => (cube_rates q hq i).1)
      univ P sup hp with ⟨good,eq⟩|⟨bad,le⟩
  · have ee := congrArg (scaleC q C * ·) eq
    exact ⟨iff_of_true ee good,fun h => (h.ne ee).elim⟩
  have b := (div_le_iff₀ hp).mp le
  have l := le.trans_lt (sub_lt_self _ (prod_pos fun i _ => (cube_rates q hq i).1))
  have lt := mul_lt_mul_of_pos_left ((div_lt_one hp).mp l) hs
  refine ⟨iff_of_false lt.ne bad,fun _ => ?_⟩
  rw [mul_left_comm (1 - _)]
  exact mul_le_mul_of_nonneg_left b hs.le
end Ferrers
