import Ferrers.Assembly
import Ferrers.Checker
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem single_loss (hi : i ∈ s) (hp : 0 < Hbox w o s P) (a : V i) :
    minor w o s P / Hbox w o s P ≤
      minor w o (s.erase i) (atLabel i a P) / Hbox w o (s.erase i) (atLabel i a P) := by
  let t := s.erase i
  let D := fun a => minor w o t (atLabel i a P)
  let H := fun a => Hbox w o t (atLabel i a P)
  let S := pieces o t i P
  have hn : i ∉ t := notMem_erase _ _
  obtain ⟨hh,hl⟩ := split_pos w o hi hp
  have hv := vert_pos _ _ hl
  have up : minor w o s P ≤ (∏ a, D a) * vert S (w.p i) := by
    conv_lhs => rw [← insert_erase hi]
    exact minor_split o t i w hn P
  have eh : Hbox w o s P = (∏ a, H a) * vert S (w.p i) := by
    conv_lhs => rw [← insert_erase hi]
    exact H_split o t i w hn P
  apply (div_le_div_iff₀ hp (hh a)).mpr
  refine (mul_le_mul_of_nonneg_right up (hh a).le).trans ?_
  rw [eh,← prod_erase_mul _ D (mem_univ a),← prod_erase_mul _ H (mem_univ a)]
  have rest : (∏ b ∈ univ.erase a, D b) ≤ ∏ b ∈ univ.erase a, H b :=
    prod_le_prod (fun b _ => D_nn w o t _) (fun b _ => kernel_bound o t w _)
  change _ * H a ≤ D a * _
  have nn : 0 ≤ D a := D_nn w o t _
  have pos : 0 < H a := hh a
  have he : 0 < vert S (w.p i) := hv
  linarith only [mul_le_mul_of_nonneg_right rest (mul_nonneg nn (mul_pos pos he).le)]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem repeat_step (i : I) (a : V i) (P : Rel V) (q : Bool) :
    step q i a a P = atLabel i a P := by
  funext x;cases q <;> simp [step,atLabel]

theorem box_pos (hi : i ∈ s) (hp : 0 < Hbox w o s P) (sq : Squares s P)
    (q : Bool) (a b : V i) : 0 < Hbox w o (s.erase i) (step q i a b P) := by
  have hh := (split_pos w o hi hp).1
  have h := mul_pos (hh a) (hh b)
  rw [← box_same w o sq hi a b] at h
  cases q
  · exact pos_of_mul_pos_left h (H_nn _ _ _ _)
  · exact pos_of_mul_pos_right h (H_nn _ _ _ _)

theorem ratio_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (h : a ≤ c) (h' : b ≤ d) :
    a*b/(c*d) ≤ a/c ∧ a*b/(c*d) ≤ b/d := by
  rw [← div_mul_div_comm]
  exact ⟨mul_le_of_le_one_right (div_nonneg ha hc.le) ((div_le_one hd).mpr h'),
    mul_le_of_le_one_left (div_nonneg hb hd.le) ((div_le_one hc).mpr h)⟩

theorem box_restrict (hi : i ∈ s) (hp : 0 < Hbox w o s P) (sq : Squares s P)
    (q : Bool) (a b : V i) (g : ℝ) (hg : g ≤ 1) (low : a ≠ b → g ≤ w.odds i a b) :
    minor w o s P / Hbox w o s P ≤ 1 - g * (1 - minor w o (s.erase i) (step q i a b P) /
    Hbox w o (s.erase i) (step q i a b P)) := by
  let z (r : Bool) := minor w o (s.erase i) (step r i a b P) /
    Hbox w o (s.erase i) (step r i a b P)
  have le : z q ≤ 1 := (div_le_one (box_pos w o hi hp sq q a b)).mpr (kernel_bound o _ w _)
  change _ ≤ 1 - g * (1-z q)
  by_cases ne : a = b
  · have up : minor w o s P / Hbox w o s P ≤ z q := by
      unfold z
      rw [ne,repeat_step]
      exact single_loss w o hi hp b
    linarith only [up,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr le)]
  have up := (assembly w o hi hp).1 a b ne
  rw [← box_same w o sq hi a b] at up
  have r := ratio_pair (D_nn w o _ _) (D_nn w o _ _) (box_pos w o hi hp sq false a b)
    (box_pos w o hi hp sq true a b) (kernel_bound o _ w _) (kernel_bound o _ w _)
  refine up.trans (sub_le_sub_left ?_ _)
  exact mul_le_mul (low ne) (sub_le_sub_left (by cases q;exact r.1;exact r.2) _)
    (sub_nonneg.mpr le) (w.bounds i ne).1.le

end Ferrers
