import Covering.Incidence
import Covering.Credit

/-! Actual local lists realize every clean subface as a singleton label.
Tests quantify over cosets only and have no ambient dimension parameter. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube

variable {I : Type} [Fintype I] [DecidableEq I] {q d l h b k : ℕ} [NeZero q]
    {P A : Cell I q} {D : Finset I} {x : I → Fin q}
    {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] {v : I → V}
    {s : Label V q → Bool} {p y C u : ℝ}

def pre (v : I → V) (s : Label V q → Bool) (P : Cell I q) :=
  ¬Indep v (live P) ∨ s (label v P) = true

def charge (v : I → V) (D : Finset I) (p : ℝ) (s : Label V q → Bool) (P : Cell I q) :=
  (if pre v s P then (1:ℝ) else 0) + if Clean v D P then 0 else p

def test (U : Label V q) (d l h b : ℕ) (p : ℝ) (r : Fin (d-h) → Label V q)
    (s : Label V q → Bool) :=
  bill (layer (Fin (d-h)) q l) (candidate U r)
    (fun f => weight q d h b (h + (bottom f).card)) p s

omit [DecidableEq I] [Binary V] in
lemma charge_nn (hp : 0 ≤ p) : 0 ≤ charge v D p s P := by
  unfold charge; split <;> split <;> positivity

lemma actual_eq (v : I → V) {e : Fin k ↪ I}
    (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ row D x l) (hp : P ∈ cont D A l) :
    candidate (lower v A) (actual (lower v A) v e) (cut e P) = label v P :=
  candidate_actual _ _ _ _ _ (cont_live he ha hp) (cont_agree hp) (fun _ => rfl)

theorem actual_solo {e : Fin k ↪ I} (hc : (dirs D A).card = k)
    (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ row D x l) (hp : P ∈ cont D A l) (h : Clean v D P) :
    solo (layer (Fin k) q l) (candidate (lower v A) (actual (lower v A) v e)) (cut e P) := by
  intro f hf eq
  rw [← cut_image hc he (read A)] at hf
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp hf
  rw [actual_eq v he ha hq,actual_eq v he ha hp] at eq
  rw [h.unique (cont_sub ha hp) (cont_sub ha hq) eq]

lemma actual_pay (hs : 0 ≤ p) (s : Label V q → Bool) {e : Fin k ↪ I}
    (hc : (dirs D A).card = k) (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ row D x l) (hp : P ∈ cont D A l) :
    pay (layer (Fin k) q l) (candidate (lower v A) (actual (lower v A) v e)) p s (cut e P)
      ≤ charge v D p s P := by
  unfold pay charge
  split
  · rw [actual_eq v he ha hp]
    apply le_add_of_le_of_nonneg
    · unfold bit
      by_cases hx : s (label v P) = true
      · rw [if_pos hx,if_pos (show pre v s P from Or.inr hx)]
      rw [if_neg hx]; split <;> norm_num
    split <;> positivity
  next hn =>
    rw [if_neg (mt (actual_solo hc he ha hp) hn)]
    exact le_add_of_nonneg_left (by split <;> norm_num)

theorem actual_bill (hs : 0 ≤ p) (s : Label V q → Bool) (b : ℕ) {e : Fin (D.card-h) ↪ I}
    (hc : (dirs D A).card = D.card-h) (he : ∀ i, i ∈ dirs D A ↔ ∃ j, e j = i)
    (ha : A ∈ part D x l h) :
    test (lower v A) D.card l h b p (actual (lower v A) v e) s ≤
      ∑ P ∈ cont D A l, weight q D.card h b (level D P) * charge v D p s P := by
  rw [test,bill,← cut_image hc he (read A),sum_image (cut_inj he ..)]
  refine sum_le_sum fun P hp => ?_
  rw [cut_image hc he,cont_level he hp,(mem_part.mp ha).2]
  exact mul_le_mul_of_nonneg_left (actual_pay hs s hc he (mem_part.mp ha).1 hp) weight_nn

variable [Fintype V]

def fires (U : Label V q) (d l h b : ℕ) (p y : ℝ) (s : Label V q → Bool) :=
  ∃ r : Fin (d-h) → ↥(pool U), test U d l h b p (fun i => (r i).val) s < y

theorem silent (hs : 0 ≤ p) (ha : A ∈ part D x l h)
    (hn : ¬fires (lower v A) D.card l h b p y s) :
    y ≤ ∑ P ∈ cont D A l, weight q D.card h b (level D P) * charge v D p s P := by
  have hc : (dirs D A).card = D.card-h := by rw [dirs_card,(mem_part.mp ha).2]
  obtain ⟨e,he⟩ := enumerate hc
  apply le_trans _ (actual_bill hs s b hc he ha)
  exact le_of_not_gt fun h' => hn ⟨fun i =>
    ⟨actual (lower v A) v e i,mem_image_of_mem _ (mem_univ _)⟩,h'⟩

omit [Binary V] in
theorem test_risk (U : Label V q) (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 < C)
    (hw : ∀ j, weight q d h b j ≤ C) (hu : 0 ≤ u) (hb : h ≤ b)
    (ha : 0 < size q d l h) :
    risk (fun _ => p) (fires U d l h b p y) ≤
      ((pool U).card:ℝ)^(d-h) * failBound u y p C (tail q d l b) := by
  unfold fires
  let P := fun (r : Fin (d-h) → ↥(pool U)) s => test U d l h b p (fun i => (r i).val) s < y
  refine (Covers.Sample.union _ (fun _ => hp) P).trans ?_
  have he : ∀ r, risk (fun _ => p) (P r) ≤ failBound u y p C (tail q d l b) := by
    intro r
    rw [← mass_eq hb ha]
    exact bill_tail (layer (Fin (d-h)) q l) (candidate U (fun i => (r i).val))
      (fun f => weight q d h b (h + (bottom f).card)) hp hc
      (fun _ _ => ⟨weight_nn,hw _⟩) hu
  refine (sum_le_sum fun r _ => he r).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_pow]

theorem pool_bound {R L e : ℕ} (v : I → Bits R) (A : Cell I q) (hi : Indep v (bottom A))
    (hr : R ≤ (bottom A).card + L + e) :
    (pool (lower v A)).card ≤ 2^(L + e + (Nat.log 2 q + 1)) := by
  have he := pool_card (tagged v A) (bottom A)
  rw [(tagged_indep hi).card,Fintype.card_prod,bits_card,bits_card,← pow_add] at he
  apply le_of_mul_le_mul_right _ (show 0 < 2^(bottom A).card by positivity)
  rw [lower,he,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cube
