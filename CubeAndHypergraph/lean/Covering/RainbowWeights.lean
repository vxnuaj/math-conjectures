import Covering.RainbowPair

/-! If no two different palettes can jointly have more than m
partners, a single distinguished palette pays for every pair. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
open Law Lower
variable {C W E : Type} [Fintype C] [DecidableEq C] [Fintype W] [Fintype E]
    {r m : ℕ}

lemma sum_flag (P : E → Prop) [DecidablePred P] :
    ∑ e, flag (P e) = ((univ.filter P).card:ℝ) := by
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : P e <;> simp [h,flag]

omit [Fintype C] [DecidableEq C] in
lemma all_bright (G : E → Finset W) (f : W → C) (g : C → Fin r) :
    ∑ e, bright ((G e).val.map f) g ≤ (best G r:ℝ) := by
  simp only [bright,Multiset.map_map]
  rw [sum_flag]
  exact Nat.cast_le.mpr (bound G (g ∘ f))

lemma weighted (G : E → Finset W) (f : W → C) (hr : 2 ≤ r)
    (b : E → ℕ) (hb : ∀ e, b e ≤ m)
    (hh : ∀ e, 0 < b e → ((G e).val.map f).Nodup ∧ ((G e).val.map f).card = r)
    (h2 : ∀ i j, (G i).val.map f ≠ (G j).val.map f → b i + b j ≤ m) :
    2*chance r*(∑ e, (b e:ℝ)) ≤ (best G r:ℝ)*m := by
  by_cases h : ∃ e, 0 < b e
  swap
  · push Not at h
    have hh' (e) : b e = 0 := by have := h e; omega
    simp [hh']
    positivity
  obtain ⟨e,he⟩ := h
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ (univ_nonempty_iff.mpr ⟨e⟩) b
  have hmax (j) : b j ≤ b i := hi ▸ le_sup (f:=b) (mem_univ j)
  obtain ⟨ha,hta⟩ := hh i (he.trans_le (hmax e))
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  let a := (G i).val.map f
  let Q := flat (C → Fin r)
  have hp : 0 < Q.avg (bright a) := (chance_pos (by omega : 0 < r)).trans_le (basic ha hta)
  apply le_of_mul_le_mul_left _ hp
  have ht (j) : 2*chance r*Q.avg (bright a)*b j ≤
      Q.avg (fun g => bright a g * bright ((G j).val.map f) g)*m := by
    apply contribution hr ha hta (hb j) (hh j)
    intro hn
    have := h2 j i hn
    have := hmax j
    omega
  rw [mul_left_comm,← mul_assoc, mul_sum]
  apply (sum_le_sum fun j _ => ht j).trans
  rw [← sum_mul,← Q.sum_avg (fun j g => bright a g * bright ((G j).val.map f) g),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Q.mul]
  apply Q.mono
  intro g
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (all_bright G f g) (flag_nn _)

end Covers.Partite
