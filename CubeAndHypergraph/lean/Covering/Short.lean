import Covering.Quota

/-! Coupled labels. Projection onto a short prefix detects where a
second sample is needed. Its cost is charged to the probability of
dependence in that prefix. -/
open Finset Real Classical
noncomputable section
namespace Cube.Focus
variable {I : Type} [Fintype I] [DecidableEq I]
    {q r a e z : ℕ} [NeZero q] {p : ℝ}
    {V W : Type} [AddCommGroup V] [DecidableEq V] [Binary V]
    [AddCommGroup W] [DecidableEq W] [Binary W]
    {w : I → V × W} {P : Cell I q}

def short (w : I → V × W) := fun i => (w i).1

def exception (L : Label (V × W) q) : Prop :=
  ∃ y ∈ L, y.1.1 = 0 ∧ y.1 ≠ 0

omit [DecidableEq I] [Binary V] [Binary W] in
lemma exception_bad (he : exception (label w P)) :
    ¬Indep (short w) (live P) := by
  obtain ⟨y,hy,hy',hn⟩ := he
  obtain ⟨U,hU,hu⟩ := mem_sums.mp (tagged_proj hy)
  intro hi
  have k : (∑ i ∈ U, short w i) = 0 := by
    have e := congrArg Prod.fst hu
    rw [Prod.fst_sum] at e
    exact e.trans hy'
  rw [hi U hU k,sum_empty] at hu
  exact hn hu.symm

omit [DecidableEq I] [Binary V] [Binary W] in
lemma exception_of_bad (hw : Indep w (live P)) (hv : ¬Indep (short w) (live P)) :
    exception (label w P) := by
  unfold Indep at hv
  push Not at hv
  obtain ⟨U,hU,h0,hne⟩ := hv
  refine ⟨∑ i ∈ U, tagged w P i,mem_sums.mpr ⟨U,hU,rfl⟩,?_,?_⟩
  · rw [Prod.fst_sum,Prod.fst_sum]
    exact h0
  rw [Prod.fst_sum]
  exact fun he => hne.ne_empty (hw U hU he)

def countDep (v : I → V) (S : Finset (Cell I q)) :=
  ((S.filter (fun P => ¬Indep v (live P))).card : ℝ)

variable [Fintype V] [Fintype W]

omit [Binary V] in
lemma expected_dep (S : Finset (Cell I q)) (e r : ℕ) (h : Fintype.card V = 2^r)
    (hc : ∀ A ∈ S, (live A).card + e ≤ r) :
    ∑ v : I → V, countDep v S ≤ ∑ _ : I → V, (1/(2:ℝ)^e)*S.card := by
  have per (A) (ha : A ∈ S) :
      (univ.filter (fun v : I → V => ¬Indep v (live A))).card * 2^e ≤
        Fintype.card (I → V) := by
    have hh := dep_card (V := V) (live A)
    rw [h] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2^(live A).card by positivity)
    rw [mul_left_comm]
    apply le_trans _ hh
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hc A ha))
  have ht : (∑ v : I → V, (S.filter (fun A => ¬Indep v (live A))).card * 2^e) ≤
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
omit [AddCommGroup V] [DecidableEq V] [Binary V] [AddCommGroup W] [DecidableEq W] [Binary W] in

lemma sum_short (f : (I → V) → ℝ) :
    (∑ w : I → V × W, f (short w)) =
    ∑ v : I → V, (Fintype.card (I → W):ℝ) * f v := by
  let g := Equiv.arrowProdEquivProdArrow I (fun _ => V) (fun _ => W)
  rw [show (∑ w : I → V × W, f (short w)) =
      ∑ t : (I → V) × (I → W), f t.1 from g.sum_comp (fun t => f t.1)]
  simp [Fintype.sum_prod_type]

theorem coupled (S T : Finset (Cell I q)) (hp : 0 ≤ p)
    (hc : ∀ A ∈ S, (live A).card + e ≤ r+a)
    (ht : ∀ A ∈ T, (live A).card + z ≤ r) :
    ∃ w : I → Bits r × Bits a,
      countDep w S + p * countDep (short w) T ≤
      (1/2^e)*S.card + p*((1/2^z)*T.card) := by
  have long := expected_dep (V := Bits r × Bits a) S e (r+a) (by simp [pow_add]) hc
  have sm := expected_dep (V := Bits r) T z r (bits_card _) ht
  let X := I → Bits r × Bits a
  have sh : (∑ w : X, countDep (short w) T) ≤ ∑ _ : X, (1/(2:ℝ)^z)*T.card := by
    rw [sum_short (W := Bits a) (fun v => countDep v T),
      sum_short (W := Bits a) (fun _ : I → Bits r => (1/(2:ℝ)^z)*T.card),
      ← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left sm (by positivity)
  have ag := add_le_add long (mul_le_mul_of_nonneg_left sh hp)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib] at ag
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty ag
  exact ⟨w,hw⟩

lemma pool_pow {v : I → V} {R : ℕ} (hi : Indep v (bottom P))
    (hc : Fintype.card V = 2^r)
    (hr : r + (Nat.log 2 q+1) ≤ R + (bottom P).card) :
    (pool (lower v P)).card ≤ 2^R := by
  have he := pool_card (tagged v P) (bottom P)
  rw [(tagged_indep hi).card,Fintype.card_prod,hc,bits_card,← pow_add] at he
  apply le_of_mul_le_mul_right _ (show 0 < 2^(bottom P).card by positivity)
  rw [lower,he,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hr

end Cube.Focus
