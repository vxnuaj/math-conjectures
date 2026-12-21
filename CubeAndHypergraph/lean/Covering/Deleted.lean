import Covering.Missing

/-! The price of satisfying all constraints when one image edge is
forbidden. A zero remaining sum forces full density. -/
open Finset
noncomputable section
namespace Covers.Lower
open Classical

variable {W : Type} [Fintype W] [DecidableEq W]
    (A : Finset (Finset W)) (f : W → W) {t r : ℕ}

omit [Fintype W] in
lemma cap_accepted (P : Multiset W → Prop) (hit : accepted A t f P) :
    (t:ℝ) ≤ ∑ z ∈ labels A f, (cap A f t z : ℝ)*flag (P z) := by
  let S := (labels A f).filter P
  have h : t ≤ score A f t S id := by
    by_contra! lt
    have b := lowScore A f t S id lt
    apply b.not_ge
    apply le_trans hit
    apply card_le_card
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_image_of_mem _ ha,hp⟩⟩
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [score,Nat.cast_sum,sum_filter]
  apply sum_le_sum
  intro z hz
  simp [flag,S,hz]

theorem deleted (hr : ∀ x ∈ A, x.card = r) (ht : t ≤ A.card) (hp : 0 < t)
    (proper : ∀ a ∈ A, (a.val.map f).Nodup) (z : Multiset W) (hz : z ∈ labels A f) :
    density A r t = 1 ∨ (t:ℝ) ≤ density A r t *
      ((numerator A f t:ℝ) - cap A f t z) := by
  let B := labels A f
  have info (a : Multiset W) (ha : a ∈ B) : a.Nodup ∧ a.card = r := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨proper x hx,by rw [Multiset.card_map]; exact hr _ hx⟩
  let e : Finset W := ⟨z,(info z hz).1⟩
  let x : ↥B → Finset W := fun a => ⟨a.val,(info _ a.property).1⟩
  let w (a : ↥B) : ℝ := cap A f t a.val
  let i₀ : ↥B := ⟨z,hz⟩
  let T := univ.erase i₀
  have e' : (∑ i ∈ T, w i) = (numerator A f t:ℝ) - cap A f t z := by
    rw [eq_sub_iff_add_eq,show (cap A f t z:ℝ) = w i₀ from rfl]
    unfold T w
    rw [sum_erase_add _ _ (mem_univ _),sum_coe_sort B (fun a => (cap A f t a:ℝ)),
      numerator,Nat.cast_sum]
  rw [← e']
  apply missing A hr ht (fun _ : Unit => f) (fun _ => proper) e x
    (fun a => (info _ a.property).2.trans (info z hz).2.symm) T w
    (fun _ => Nat.cast_nonneg _) (by positivity)
  intro P hit h
  have b := cap_accepted A f P (hit ())
  have s := sum_erase_add univ (fun i => w i * flag (P (x i).val)) (mem_univ i₀)
  rw [show flag (P (x i₀).val) = 0 from if_neg h,mul_zero,add_zero] at s
  unfold T
  rw [s]
  rw [← sum_coe_sort B (fun a => (cap A f t a:ℝ)*flag (P a))] at b
  exact b

/-- At t=1 this includes the Sidorenko bound for a simple family. -/
theorem basic_gap (hr : ∀ x ∈ A, x.card = r) (hp : 0 < t) (ht : t < A.card) :
    (t:ℝ) ≤ density A r t * ((A.card:ℝ)-1) := by
  obtain ⟨e,he⟩ := card_pos.mp (hp.trans ht)
  have q := local_gap A hr ht.le (fun _ : Unit => id)
    (fun _ a _ => by rw [Multiset.map_id]; exact a.nodup) A e he
    (fun a ha => (hr a ha).trans (hr e he).symm) hp (fun P h _ => by
      simpa only [accepted,Multiset.map_id] using h ())
  rcases q with h|h
  · rw [h,one_mul,le_sub_iff_add_le]
    exact_mod_cast ht
  exact h

end Covers.Lower
