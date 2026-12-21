import Completion.Stability

/-! The antichain identity with the actual tail probabilities and
the minimum over all ample predicates. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Stab Signed

variable {I : Type} [Fintype I] [DecidableEq I]

theorem packing_set {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (p : Law W) (hp : full p) (E : Finset (Point W))
    (h : ∀ (i : I) (x y : Point W), x ∈ E → y ∈ E → (∀ j, j ≠ i → x j = y j) → x = y) :
    (∑ x ∈ E, Stab.wt p x) ^ (Fintype.card I + 1) ≤ ∑ x ∈ E, Stab.wt p x ^ 2 := by
  let g : E → Point W := Subtype.val
  have hc : Law.Code g := fun i x y e =>
    Subtype.ext (h i x y x.property y.property (fun j hj => congrFun e ⟨j,hj⟩))
  have b := packing p hp g hc
  rw [← sum_coe_sort E (Stab.wt p),← sum_coe_sort E (fun x => Stab.wt p x ^ 2)]
  exact b

open Layer
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (k : J → I → Fin n)

def tail (p : Law (Layer.V I n)) (i : I) (u : Fin n) :=
  ∑ a ∈ univ.filter (fun a : Fin n × Fin 2 => u ≤ a.1), p.p i a

omit [Fintype I] [DecidableEq I] in
theorem tail_residual (p : Law (Layer.V I n)) (hp : full p) (i : I) (u : Fin n) (b : Fin 2) :
    Stab.residual p Layer.rank i (u,b) = tail p i u := by
  rw [Stab.residual,← hp i,← sum_sub_distrib,tail,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : u ≤ a.1
  · simp [h,Layer.rank,not_lt.mpr (show u.val ≤ a.1.val from h)]
  simp [h,Layer.rank,show a.1.val < u.val from lt_of_not_ge h]

def blockPrice (p : Law (Layer.V I n)) (j : J) :=
  ∏ i, p.p i (k j i,0) * p.p i (k j i,1) /
    ((tail p i (k j i) - p.p i (k j i,0)) * (tail p i (k j i) - p.p i (k j i,1)))

variable [NeZero n] [Nontrivial I] (e : I ≃ Fin (Fintype.card I))

theorem layers (h : Anti k) (w : ∀ i, Layer.V I n i → ℝ) (hw : ∀ i a, 0 < w i a)
    (pos : 0 < H (normal w hw) (family k)) :
    let p := normal w hw
    let S := family k
    R e w hw S = (∏ j, (1 - blockPrice k p j)) ∧
      (∀ b : J → Fin 2, BoxTest (chosen k b)) ∧
      R e w hw S ≤ Real.exp (-(rho p S)^(Fintype.card I + 1)) := by
  let o : Point (Layer.V I n) := fun _ => (0,0)
  rw [H_eq _ o,← Hbox_eq] at pos
  dsimp only
  rw [R_minor o]
  refine ⟨?_,fun b => (box_test_iff _).mpr (choose_one k _ o h pos b),?_⟩
  · rw [layer_formula k h _ o pos]
    simp only [blockPrice,Stab.odds,tail_residual _ (normal_full w hw)]
  obtain ⟨T,ht,b⟩ := weighted k _ o h (normal_full w hw) pos
  exact b.trans (Real.exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_left₀ (rho_nn _ _) (rho_le _ _ _ ht) _)))

abbrev uniformRatio := R e (units I n) (fun _ _ => one_pos) (family k)

omit [Fintype J] [DecidableEq J] in
theorem quotient_eq (o : Point (Layer.V I n)) : uniformRatio k e = quotient k o := by
  rw [uniformRatio,R_eq o,quotient,law,Hbox_eq]

/-- Equation (28), allowing the empty antichain. -/
theorem middle (h : Anti k) (hs : small k) (hn : 2 ≤ n) :
    let p := law I n
    let S := family k
    let r := uniformRatio k e
    0 < H p S ∧ 0 < r ∧
      rho p S = (Fintype.card J : ℝ)/(2*(n:ℝ))^Fintype.card I ∧
      rho p S ^ (Fintype.card I + 1) ≤ -Real.log r ∧
      -Real.log r ≤ 2 * (Fintype.card J : ℝ)/(n:ℝ)^(2*Fintype.card I) := by
  let o : Point (Layer.V I n) := fun _ => (0,0)
  obtain ⟨hp,a,c,l,b,u⟩ := endpoint k o h hs hn
  have eq : rho (law I n) (family k) = target k := by
    obtain ⟨T,ht,d⟩ := nearest (law I n) (family k)
    exact le_antisymm ((rho_le _ _ _ a).trans_eq c) ((l T ht).trans_eq d.symm)
  have pr := (Real.exp_pos _).trans_le b
  dsimp only
  rw [H_eq _ o,quotient_eq k e o,eq]
  refine ⟨?_,pr,rfl,?_,?_⟩
  · simpa only [law,Hbox_eq] using hp
  · linarith only [(Real.log_le_iff_le_exp pr).mpr u]
  have low := (Real.le_log_iff_exp_le pr).mpr b
  rw [mul_comm 2 (Fintype.card I),pow_mul]
  rw [neg_mul,neg_div] at low
  linarith only [low]

end Ferrers.Article
