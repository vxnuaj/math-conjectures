import Completion.Parameters
import Enumeration.Attaining
import Enumeration.Complete
import Signed.Two

/-! Equation (7) and the largest strict ratio in the signed model. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Stab Signed Enumeration

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I))

theorem complete :
    tau (V := V) e (fun _ _ => 1) univ = ∏ i, (Fintype.card (V i) : ℝ) ^
      (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  rw [tau_complete,complete_mass]

theorem complete_integral :
    (∑ T : Finset (Point V), if SpanningTree e T then Nat.card (Homology e T) ^ 2 else 0) =
      ∏ i, Fintype.card (V i) ^ (∏ j ∈ univ.erase i, (Fintype.card (V j) - 1)) := by
  have h := complete (V := V) e
  simp only [tau,powerset_univ,faceWeight,prod_const_one,mul_one] at h
  apply Nat.cast_injective (R := ℝ)
  simpa only [Nat.cast_sum,Nat.cast_prod,Nat.cast_pow,Nat.cast_ite,Nat.cast_zero] using h

variable [∀ i, Nontrivial (V i)] (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)

/-- A maximum, with no assumption that a strict ratio be positive. -/
theorem maximum :
    let p := normal w hw
    IsGreatest {r : ℝ | ∃ S, 0 < H p S ∧ R e w hw S < 1 ∧ R e w hw S = r}
      (1 - ∏ i, gamma p i) := by
  let o := Classical.arbitrary (Point V)
  dsimp only
  simp_rw [R_minor o,H_eq _ o,← Hbox_eq]
  exact greatest_strict (normal w hw) o

theorem attainment (a b : Point V) (h : ∀ i, a i ≠ b i)
    (m : ∀ i, (normal w hw).odds i (a i) (b i) = gamma (normal w hw) i) :
    let S := twoPoints a b
    0 < H (normal w hw) S ∧ R e w hw S = 1 - ∏ i, gamma (normal w hw) i ∧ R e w hw S < 1 := by
  have u := two_deficit e w hw a b h
  dsimp only at u ⊢
  rw [← omitted_pair,R,H,available_omitted]
  simp_rw [m] at u
  exact ⟨u.1,by linarith only [u.2],
    sub_pos.mp (u.2.trans_gt (prod_pos fun i _ => (gamma_rates _ i).1))⟩

theorem uniform_maximum :
    let z := fun (i : I) (_ : V i) => (1:ℝ)
    let hz := fun (i : I) (_ : V i) => one_pos (α := ℝ)
    IsGreatest {r : ℝ | ∃ S, 0 < H (normal z hz) S ∧
      R e z hz S < 1 ∧ R e z hz S = r}
      (1 - ∏ i, 1 / ((Fintype.card (V i):ℝ)-1)^2) := by
  simpa only [uniform_gamma] using maximum e (V := V) (fun _ _ => 1) (fun _ _ => one_pos)

omit [Fintype I] [DecidableEq I] [Nontrivial I] [∀ i, Nontrivial (V i)] in
theorem binary_odds (i : I) (hi : Fintype.card (V i) = 2) (a b : V i) (hne : a ≠ b) :
    (normal w hw).odds i a b = 1 := by
  let p := normal w hw
  have eq : ({a,b} : Finset (V i)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hi,hne])
  have h := normal_full w hw i
  rw [← eq,sum_pair hne] at h
  change p.p i a + p.p i b = 1 at h
  change p.odds i a b = _
  rw [Law.odds,show 1-p.p i a = p.p i b by linarith,
    show 1-p.p i b = p.p i a by linarith,mul_comm (p.p i b),
    div_self (mul_pos (p.pos _ _) (p.pos _ _)).ne']

theorem binary_strict (h : ∀ i, Fintype.card (V i) = 2) :
    IsGreatest {r : ℝ | ∃ S, 0 < H (normal w hw) S ∧ R e w hw S < 1 ∧ R e w hw S = r} 0 := by
  have eq (i) : gamma (normal w hw) i = 1 := by
    obtain ⟨a,b,hne,ha⟩ := gamma_attained (normal w hw) i
    exact ha.trans (binary_odds w hw i (h i) a b hne)
  simpa only [eq,prod_const_one,sub_self] using maximum e w hw

end Ferrers.Article
