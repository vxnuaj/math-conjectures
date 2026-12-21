import Covering.Local

/-! Two finite averaging arguments. First choose the vector assignment
and then the labels, using the cost of a union bound at each individual
face. No events attached to different faces need be independent. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube

variable {X Y : Type} [Fintype Y] [DecidableEq Y] {p r : ℝ}

lemma risk_subadd {E F : (Y → Bool) → Prop}
    (hp : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) :
    risk g (fun s => E s ∨ F s) ≤ risk g E + risk g F := by
  unfold risk; rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h := mass_nonneg hp s
  by_cases he : E s <;> by_cases hf : F s <;> simp [he,hf,h]

lemma risk_bit (i : Y) :
    risk (fun _ : Y => p) (fun s => s i = true) = p :=
  by
    apply Eq.trans _ (marginal (fun _ => p) i)
    unfold risk
    exact sum_congr rfl fun s _ => by cases h : s i <;> simp [h]

lemma risk_total (g : Y → ℝ) (hp : ∀ i, g i ∈ Set.Icc (0:ℝ) 1)
    (P : (Y → Bool) → Prop) : risk g P ≤ 1 := by
  rw [← mass_total g,risk]
  apply sum_le_sum; intro s _
  split
  · exact le_rfl
  exact mass_nonneg hp _

lemma average_risk (g : Y → ℝ) (hp : ∀ i, g i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset X) (P : (Y → Bool) → X → Prop) :
    ∃ s, ((S.filter (P s)).card:ℝ) ≤ ∑ x ∈ S, risk g (fun s => P s x) := by
  let cost := fun s => ((S.filter (P s)).card:ℝ)
  have he : (∑ s, mass g s * cost s) = ∑ x ∈ S, risk g (fun s => P s x) := by
    unfold cost risk
    simp_rw [card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    refine sum_congr rfl fun s _ => ?_
    by_cases h : P s x <;> simp [h]
  obtain ⟨s,hs⟩ : ∃ s, 0 < mass g s := by
    by_contra! hn
    have h := sum_nonpos (s := univ) (f := mass g) (fun i _ => hn i)
    rw [mass_total] at h; norm_num at h
  rw [← he]
  by_contra! hn
  let m := (∑ s, mass g s * cost s)
  have h : (∑ s, mass g s * m) < m := by
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i).le (mass_nonneg hp i))
      ⟨s,mem_univ _,mul_lt_mul_of_pos_left (hn s) hs⟩
  rw [← sum_mul,mass_total,one_mul] at h
  exact lt_irrefl _ h

variable {I : Type} [Fintype I] [DecidableEq I] {q d l h b e L k R : ℕ} [NeZero q]
    {A : Cell I q} {S : Finset (Cell I q)} {C y u : ℝ}

theorem choose_vectors (S : Finset (Cell I q)) (e R : ℕ)
    (hc : ∀ A ∈ S, (live A).card + e ≤ R) :
    ∃ v : I → Bits R, ((S.filter (fun A => ¬Indep v (live A))).card:ℝ) ≤
      (1/2^e) * S.card := by
  let E := fun (v : I → Bits R) => S.filter (fun A => ¬Indep v (live A))
  have h : ∀ A ∈ S, (univ.filter (fun v : I → Bits R => ¬Indep v (live A))).card * 2^e ≤
      Fintype.card (I → Bits R) := by
    intro A ha
    have hh := dep_card (V := Bits R) (live A)
    rw [bits_card] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2^(live A).card by positivity)
    rw [mul_left_comm]
    exact le_trans (by rw [← pow_add]; gcongr <;> first | decide | exact hc A ha) hh
  have hc : (∑ v, (E v).card * 2^e) ≤ ∑ _ : I → Bits R, S.card := by
    simp only [E,card_filter,sum_mul]
    rw [sum_comm,sum_const,card_univ,smul_eq_mul,mul_comm]
    apply le_trans _ (sum_const_nat (s := S) (f := fun _ => Fintype.card (I → Bits R))
      (by intros; rfl)).le
    refine sum_le_sum fun A ha => ?_
    simpa only [card_filter,sum_mul] using h A ha
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty hc
  refine ⟨v,?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hv

def tests (q d h L e : ℕ) := (L + d + e + (Nat.log 2 q + 1)) * (d-h)

theorem choose_labels (v : I → Bits R) (S : Finset (Cell I q))
    (hr : ∀ A ∈ S, R ≤ (bottom A).card + (L+d) + e)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 < C)
    (hw : ∀ j, weight q d h b j ≤ C) (hu : 0 ≤ u) (hb : h ≤ b)
    (ha : 0 < size q d l h) (y : ℝ)
    (he : 2^tests q d h L e * failBound u y p C (tail q d l b) ≤ r) :
    ∃ s, ((S.filter (picked v d l h b p y s)).card:ℝ) ≤
      (S.filter (fun A => ¬Indep v (live A))).card + (p+r) * S.card := by
  have hpr : ∀ _ : Label (Bits R) q, p ∈ Set.Icc (0:ℝ) 1 := fun _ => hp
  have hn : 0 ≤ r := le_trans (by unfold failBound; positivity) he
  obtain ⟨s,hs⟩ := average_risk (fun _ => p) hpr S (picked v d l h b p y)
  refine ⟨s,hs.trans ?_⟩
  rw [card_filter,Nat.cast_sum,mul_comm (p+r),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun A hA => ?_
  by_cases hi : Indep v (live A)
  · simp only [hi,not_true_eq_false,if_false,Nat.cast_zero,zero_add]
    have eq : (fun s => picked v d l h b p y s A) =
        (fun s => s (label v A) = true ∨ fires (lower v A) d l h b p y s) := by
      funext s; simp [picked,pre,hi]
    rw [eq]
    apply (risk_subadd hpr).trans
    rw [risk_bit]
    apply add_le_add_right
    apply (test_risk _ hp hc hw hu hb ha).trans
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [tests,pow_mul]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast pool_bound v A (hi.mono sdiff_subset) (hr _ hA)
  apply (risk_total _ hpr _).trans
  rw [if_pos hi,Nat.cast_one]
  exact le_add_of_nonneg_right (add_nonneg hp.1 hn)

end Cube
