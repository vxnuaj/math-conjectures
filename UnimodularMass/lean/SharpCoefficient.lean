import SharpScalar
/-! Coefficient extraction with separate degree bounds. The omitted
coordinate can be chosen freely. -/
noncomputable section
open Finset Polynomial
open scoped Polynomial ComplexConjugate
namespace Mass.Stable
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  {S : Finset α} {D : α → ι → ℕ} {w : α → ℝ} {z : ι → ℝ} {h : ℕ}
  {L : ℝ} {b N : ι → ℕ}

theorem sharpAt (ht : total S D h) (hs : stable S D w)
    (ne : S.Nonempty) (hw : ∀ x ∈ S, 0 < w x) (hz : ∀ i, 0 < z i)
    (j : ι) {k : ℕ} {L : ℝ} (hl : 0 < L)
    (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ (uni S D w z j).eval x)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N i) :
    L ≤ Bits.factor (N j) * (uni S D w z j).coeff k := by
  let u := fun a => (w a : ℂ)
  let v := fun i => (z i : ℂ)
  let Q := uni S D u v j
  have pos : ∀ x : ℝ, 0 < x → 0 < (uni S D w z j).eval x := by
    intro x hx
    rw [evalUni]
    apply formPos ne hw
    intro i
    by_cases e : i = j
    · subst i; simpa using hx
    · simpa [e] using hz i
  have real (x : ℝ) : Q.eval (x:ℂ) = Complex.ofReal ((uni S D w z j).eval x) := by
    simp [Q,u,v,uni,rest,eval_finsetSum,eval_prod]
  have conjQ (x : ℂ) : Q.eval (conj x) = conj (Q.eval x) := by
    simp [Q,u,v,uni,rest,eval_finsetSum,eval_prod]
  obtain ⟨r,c,hr,eq⟩ := factorReal pos real conjQ (posSlice ht hs hz j)
  apply Bits.sharpScalar hr eq hl cap
  rw [Fintype.card_fin]
  apply natDegree_sum_le_of_forall_le
  intro x hx
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (hd x hx j))

theorem sharpLevel (ht : total S D h) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N i) (j : ι) :
    cap (level S D j (b j)) D w b (L/Bits.factor (N j)) := by
  classical
  intro z hz
  have cp (x : ℝ) (hx : 0 < x) :
      L*rest b j z*x^b j ≤ (uni S D w z j).eval x := by
    rw [evalUni,mul_assoc,← powersUpdate]
    apply hc
    intro i
    by_cases e : i = j
    · simpa [e] using hx
    · simpa [e] using hz i
  have rp : 0 < rest b j z := prod_pos fun i _ => pow_pos (hz i) _
  have m := sharpAt ht hs (capNonempty hc pos) hw hz j (mul_pos pos rp) cp hd
  rw [powersSplit b j,← coeffUni,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hz j).le _)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' (Bits.factorPos _)).mpr m

theorem sharpMany (ht : total S D h) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N i) (J : Finset ι) :
    cap (restrict S D b J) D w b (L/(∏ i ∈ J, Bits.factor (N i))) := by
  classical
  induction J using Finset.induction_on generalizing S L with
  | empty => simpa [restrict] using hc
  | @insert j J hj ih =>
    let A := level S D j (b j)
    have sub : A ⊆ S := filter_subset _ _
    have step := sharpLevel ht hs hw hc pos hd j
    have p : 0 < L/Bits.factor (N j) := div_pos pos (Bits.factorPos _)
    have se := extract ht hs hw (capNonempty step p)
    have he : total A D h := fun x hx => ht x (sub hx)
    have e : restrict S D b (insert j J) = restrict A D b J := by
      ext x
      simp [restrict,A,level,and_assoc]
    rw [e,prod_insert hj,← div_div]
    exact ih he se (fun x hx => hw x (sub hx)) step p (fun x hx => hd x (sub hx))

theorem sharpCoefficient (j : ι)
    (ht : total S D (∑ i, b i)) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N i) :
    L ≤ (∏ i ∈ univ.erase j, Bits.factor (N i)) * ∑ x ∈ S with D x = b, w x := by
  let J := univ.erase j
  have m := capSum (sharpMany ht hs hw hc pos hd J)
  have e : restrict S D b J = S.filter fun x => D x = b := by
    ext x
    simp only [restrict,mem_filter]
    refine and_congr_right fun hx => ⟨fun h => ?_,fun e i _ => by rw [e]⟩
    funext i
    by_cases hi : i = j
    · subst i
      have t := ht x hx
      rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ b (mem_univ j),sum_congr rfl h] at t
      exact Nat.add_left_cancel t
    · exact h i (mem_erase.mpr ⟨hi,mem_univ i⟩)
  rw [e] at m
  exact (div_le_iff₀' (prod_pos fun _ _ => Bits.factorPos _)).mp m
end Mass.Stable
