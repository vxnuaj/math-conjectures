import Covering.RareDebt

/-! Average the two costs for a single assignment with a short
projection, counting the original cells in each band. -/
open Finset Real Classical
noncomputable section
namespace Cube.Rare
open Focus
variable {I : Type} [Fintype I] [DecidableEq I]
    {q r a e z : ℕ} [NeZero q] {p : ℝ}
    {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V]

def countDep (c : ℕ) (v : I → V) (S : Finset (Cell I q)) :=
  ((S.filter (fun P => ¬Indep v (live (plain c P)))).card : ℝ)

variable [Fintype V]

omit [Binary V] in
lemma expected_dep (c : ℕ) (S : Finset (Cell I q)) (e r : ℕ) (h : Fintype.card V = 2^r)
    (hc : ∀ A ∈ S, (live (plain c A)).card + e ≤ r) :
    ∑ v : I → V, countDep c v S ≤ ∑ _ : I → V, (1/(2:ℝ)^e)*S.card := by
  have per (A) (ha : A ∈ S) :
      (univ.filter (fun v : I → V => ¬Indep v (live (plain c A)))).card * 2^e ≤
        Fintype.card (I → V) := by
    have hh := dep_card (V := V) (live (plain c A))
    rw [h] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2^(live (plain c A)).card by positivity)
    rw [mul_left_comm]
    apply le_trans _ hh
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hc A ha))
  have ht : (∑ v : I → V, (S.filter (fun A => ¬Indep v (live (plain c A)))).card * 2^e) ≤
      ∑ _ : I → V, S.card := by
    simp only [card_filter,sum_mul]
    rw [sum_comm,sum_const,card_univ,smul_eq_mul,mul_comm]
    apply le_trans _ (sum_const_nat (s := S) (f := fun _ => Fintype.card (I → V))
      (by intros; rfl)).le
    refine sum_le_sum fun A ha => ?_
    simpa only [card_filter,sum_mul] using per A ha
  rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div,one_mul,← mul_div_assoc,
    le_div_iff₀ (by positivity),sum_mul]
  rw [sum_const,smul_eq_mul] at ht
  unfold countDep
  exact_mod_cast ht
theorem coupled (c : ℕ) (S T : Finset (Cell I q)) (hp : 0 ≤ p)
    (hc : ∀ A ∈ S, (live (plain c A)).card + e ≤ r+a)
    (ht : ∀ A ∈ T, (live (plain c A)).card + z ≤ r) :
    ∃ w : I → Bits r × Bits a,
      countDep c w S + p * countDep c (short w) T ≤
      (1/2^e)*S.card + p*((1/2^z)*T.card) := by
  have long := expected_dep c (V := Bits r × Bits a) S e (r+a) (by simp [pow_add]) hc
  have sm := expected_dep c (V := Bits r) T z r (bits_card _) ht
  let X := I → Bits r × Bits a
  have sh : (∑ w : X, countDep c (short w) T) ≤ ∑ _ : X, (1/(2:ℝ)^z)*T.card := by
    rw [sum_short (W := Bits a) (fun v => countDep c v T),
      sum_short (W := Bits a) (fun _ : I → Bits r => (1/(2:ℝ)^z)*T.card),
      ← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left sm (by positivity)
  have ag := add_le_add long (mul_le_mul_of_nonneg_left sh hp)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib] at ag
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty ag
  exact ⟨w,hw⟩


end Cube.Rare
