import Covering.SparseExistence

/-! Optimal, with the first rank fixed and unrestricted positive
partner rank. Simplicity of both factors suffices for sharpness. -/
noncomputable section
open Finset Classical
namespace Covers.Partite
variable {W V E J : Type} [Fintype W] [Fintype V] [Fintype E] [Fintype J]
    {r s b : ℕ} {G : E → Finset W} {H : J → Finset V} {c : ℝ}

def constant (r : ℕ) : ℝ := if r = 1 then 1 else 1/(2*chance r)

lemma constant_two : constant 2 = 1 := by norm_num [constant,chance,Nat.factorial]

lemma best_one (hG : ∀ i, (G i).card = 1) : best G 1 = Fintype.card E := by
  apply le_antisymm (best_card ..)
  apply le_trans _ (bound G (fun _ => (0 : Fin 1)))
  rw [units,filter_true_of_mem,card_univ]
  intro i _
  obtain ⟨x,h⟩ := Multiset.card_eq_one.mp
    (show ((G i).val.map (fun _ => (0 : Fin 1))).card = 1 by rw [Multiset.card_map];exact hG _)
  rw [h]
  exact Multiset.nodup_singleton _

theorem one_product (hs : 0 < s) (hG : ∀ i, (G i).card = 1)
    (hH : ∀ j, (H j).card = s) :
    best (join G H) (1+s) = best G 1 * best H s := by
  apply le_antisymm _ (product_lower (by decide) hs G H)
  rw [best_one hG]
  apply best_le
  intro f
  rw [count_join hG hH]
  apply le_trans (b:=∑ _ : E, best H s) (sum_le_sum fun _ _ => single hs hH)
  simp

theorem universal (hr : 0 < r) (hs : 0 < s) (hG : ∀ i, (G i).card = r)
    (hH : ∀ j, (H j).card = s) :
    (best (join G H) (r+s):ℝ) ≤ constant r * (best G r:ℝ) * best H s := by
  by_cases h : r = 1
  · subst r
    simp [one_product hs hG hH,constant]
  have hp := chance_pos hr
  rw [constant,if_neg h,mul_assoc,one_div,le_inv_mul_iff₀ (by positivity)]
  exact product_upper (by omega) hs hG hH

/-- A single vertex set is enough. The second family uses its own
disjoint copy and consists of the complements of the first edges. -/
def witness (r s : ℕ) (c : ℝ) :=
  ∃ b : ℕ, 0 < b ∧ ∃ G : Fin b → Finset (Fin (r+s)),
    Function.Injective G ∧ (∀ i, (G i).card = r) ∧
    Function.Injective (opposite G) ∧ (∀ i, (opposite G i).card = s) ∧
    c * (best G r:ℝ) * best (opposite G) s < best (join G (opposite G)) (r+s)

lemma small_witness (r s : ℕ) (hc : c < 1) : witness r s c := by
  obtain ⟨a⟩ := has_subsets (Nat.le_add_right r s)
  let G := fun _ : Fin 1 => a.val
  have hi : Function.Injective G := Function.injective_of_subsingleton _
  have hg (i) : (G i).card = r := subset_size a
  refine ⟨1,by decide,G,hi,hg,opposite_inj hi,opposite_size hg (Fintype.card_fin _),?_⟩
  have h1 : (1:ℝ) ≤ best (join G (opposite G)) (r+s) := by
    exact_mod_cast (show 1 ≤ best (join G (opposite G)) (r+s) by
      simpa using diagonal G (Fintype.card_fin (r+s)))
  apply lt_of_lt_of_le _ h1
  by_cases h : c ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) zero_lt_one
  have hm : (best G r:ℝ) ≤ 1 := by exact_mod_cast (by simpa using best_card G r : best G r ≤ 1)
  have hh : (best (opposite G) s:ℝ) ≤ 1 := by
    exact_mod_cast (by simpa using best_card (opposite G) s : best (opposite G) s ≤ 1)
  exact ((mul_le_of_le_one_right (mul_nonneg (le_of_not_ge h) (Nat.cast_nonneg _)) hh).trans
    (mul_le_of_le_one_right (le_of_not_ge h) hm)).trans_lt hc

lemma gap {p : ℝ} (hp : 0 < p) (h : 1 ≤ c) (hc : c < 1/(2*p)) :
    ∃ ε : ℝ, 0 < ε ∧ 2*c*(p+ε) < 1 := by
  have hj : 0 < c := by linarith
  rw [lt_div_iff₀ (by positivity)] at hc
  refine ⟨(1-2*c*p)/(4*c),div_pos (by linarith) (by positivity),?_⟩
  have e : 2*c*((1-2*c*p)/(4*c)) = (1-2*c*p)/2 := by field_simp;ring
  linarith

/-- Every smaller constant fails, for each sufficiently large partner
rank. The threshold on that rank can depend on both r and c. -/
theorem sharp (hr : 0 < r) (hc : c < constant r) :
    ∃ N : ℕ, ∀ s, N ≤ s → 0 < s ∧ witness r s c := by
  by_cases h : c < 1
  · exact ⟨1,fun s hs => ⟨hs,small_witness r s h⟩⟩
  have ht : 3 ≤ r := by
    by_contra! hl
    rcases (show r = 1 ∨ r = 2 by omega) with h1|h1
    · subst r
      exact h (by simpa [constant] using hc)
    subst r
    exact h (by rwa [constant_two] at hc)
  rw [constant,if_neg (by omega : r ≠ 1)] at hc
  obtain ⟨ε,hp,hg⟩ := gap (chance_pos hr) (le_of_not_gt h) hc
  obtain ⟨k,N,_,hN⟩ := sparse ht hp
  refine ⟨N+1,?_⟩
  intro s hs
  obtain ⟨b,_,_,hb,G,hi,hG,hw,hm⟩ := hN (r+s) (by omega)
  have hn := Fintype.card_fin (r+s)
  refine ⟨by omega,b,by omega,G,hi,hG,opposite_inj hi,opposite_size hG hn,?_⟩
  have hd : (b:ℝ) ≤ best (join G (opposite G)) (r+s) := by
    exact_mod_cast (show b ≤ best (join G (opposite G)) (r+s) by simpa using diagonal G hn)
  have ho : (best (opposite G) s:ℝ) ≤ 2 := by exact_mod_cast opposite_le hw hG hn
  have cp : 0 < c := by linarith
  calc
    _ ≤ c * (best G r:ℝ) * 2 := mul_le_mul_of_nonneg_left ho (by positivity)
    _ = 2*c*(best G r:ℝ) := by ring
    _ < 2*c*((chance r + ε)*b) := mul_lt_mul_of_pos_left hm (by positivity)
    _ = 2*c*(chance r+ε)*b := by ring
    _ ≤ b := mul_le_of_le_one_left (Nat.cast_nonneg _) hg.le
    _ ≤ _ := hd

end Covers.Partite
