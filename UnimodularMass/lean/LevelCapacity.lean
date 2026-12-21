import PositiveSlice
import StableExtraction
noncomputable section
open Finset Real
namespace Mass.Stable
variable {ι α : Type} [Fintype ι] {S : Finset α} {D : α → ι → ℕ}
  {w : α → ℝ} {b : ι → ℕ} {L : ℝ} {h N : ℕ}

def cap (S : Finset α) (D : α → ι → ℕ) (w : α → ℝ) (b : ι → ℕ) (L : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 < z i) → L*powers b z ≤ form S D w z

theorem capSum (hc : cap S D w b L) : L ≤ ∑ x ∈ S, w x := by
  simpa [form,powers] using hc (fun _ => 1) (fun _ => one_pos)

theorem capNonempty (hc : cap S D w b L) (pos : 0 < L) : S.Nonempty := by
  by_contra! e
  have m := capSum hc
  rw [e,sum_empty] at m
  exact pos.not_ge m

theorem levelCap (ht : total S D h) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L) (hn : 0 < N)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N) (j : ι) :
    cap (level S D j (b j)) D w b (L/√(2*N)) := by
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
  have m := capacityAt ht hs (capNonempty hc pos) hw hz j (mul_pos pos rp) cp hn hd
  rw [powersSplit b j,← coeffUni,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hz j).le _)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' (by positivity)).mpr m

def restrict (S : Finset α) (D : α → ι → ℕ) (b : ι → ℕ) (J : Finset ι) :=
  S.filter fun x => ∀ j ∈ J, D x j = b j

theorem manyCap (ht : total S D h) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L) (hn : 0 < N)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N) (J : Finset ι) :
    cap (restrict S D b J) D w b (L/√(2*N)^J.card) := by
  classical
  induction J using Finset.induction_on generalizing S L with
  | empty => simpa [restrict] using hc
  | @insert j J hj ih =>
    let A := level S D j (b j)
    have sub : A ⊆ S := filter_subset _ _
    have step := levelCap ht hs hw hc pos hn hd j
    have p : 0 < L/√(2*N) := by positivity
    have se := extract ht hs hw (capNonempty step p)
    have he : total A D h := fun x hx => ht x (sub hx)
    have e : restrict S D b (insert j J) = restrict A D b J := by
      ext x
      simp [restrict,A,level,and_assoc]
    rw [e,card_insert_of_notMem hj,pow_succ',← div_div]
    exact ih he se (fun x hx => hw x (sub hx)) step p (fun x hx => hd x (sub hx))

theorem coefficient [Nonempty ι] [DecidableEq ι]
    (ht : total S D (∑ i, b i)) (hs : stable S D w) (hw : ∀ x ∈ S, 0 < w x)
    (hc : cap S D w b L) (pos : 0 < L) (hn : 0 < N)
    (hd : ∀ x ∈ S, ∀ i, D x i ≤ N) :
    L ≤ (√(2*N))^(Fintype.card ι - 1) * ∑ x ∈ S with D x = b, w x := by
  let j := Classical.arbitrary ι
  let J := univ.erase j
  have m := capSum (manyCap ht hs hw hc pos hn hd J)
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
  rw [e,show J.card = Fintype.card ι - 1 by
    rw [show J = univ.erase j from rfl,card_erase_of_mem (mem_univ _),card_univ]] at m
  exact (div_le_iff₀' (by positivity)).mp m
end Mass.Stable
