import Covering.Encode

/-! Integer polynomials prescribing a winning letter at every point of
an arbitrary finite subset of the real line. -/
open Finset
noncomputable section
namespace Covers.Product.Column

lemma line (q : ℚ) (x : ℝ) :
    value (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num) x =
      (q.den : ℝ) * (x - q) := by
  simp only [value,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_X,Int.coe_castRingHom,Int.cast_natCast]
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def,mul_sub,mul_div_cancel₀ _ hn]

variable {S : Type} [Fintype S] (u : S → ℝ)

lemma below_rat (i : S) : ∃ q : ℚ, (q:ℝ) < u i ∧ ∀ j, u j < u i → u j < q := by
  classical
  let T := insert (u i - 1) ((univ.image u).filter (· < u i))
  obtain ⟨b,hb,hmax⟩ := exists_max_image T id (insert_nonempty ..)
  have h : b < u i := by
    rcases mem_insert.mp hb with he|he
    · linarith
    exact (mem_filter.mp he).2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨q,hq',fun j hj => lt_of_le_of_lt (hmax _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_image_of_mem u (mem_univ j),hj⟩))) hq⟩

lemma isolate (hu : Function.Injective u) (i : S) :
    ∃ p : Polynomial ℤ, value p (u i) < 0 ∧ ∀ j, j ≠ i → 0 < value p (u j) := by
  obtain ⟨q,hq,hq'⟩ := below_rat u i
  obtain ⟨r,hr,hr'⟩ := below_rat (fun j => -u j) i
  let lineP (q : ℚ) := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
  refine ⟨lineP q * lineP (-r),?_⟩
  have e (j) : value (lineP q * lineP (-r)) (u j) =
      (q.den:ℝ) * (u j-q) * (((-r).den:ℝ) * (u j + r)) := by
    rw [value,Polynomial.eval₂_mul]
    change value (lineP q) (u j) * value (lineP (-r)) (u j) = _
    unfold lineP; rw [line,line,Rat.cast_neg,sub_neg_eq_add]
  have a : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have b : 0 < ((-r).den:ℝ) := by exact_mod_cast (-r).den_pos
  constructor
  · rw [e]
    exact mul_neg_of_pos_of_neg (mul_pos a (sub_pos.mpr hq)) (mul_neg_of_pos_of_neg b (by linarith))
  intro j hj
  rw [e]
  rcases (hu.ne hj).lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a (sub_neg.mpr (hq' j h)))
      (mul_neg_of_pos_of_neg b (by linarith))
  exact mul_pos (mul_pos a (by linarith)) (mul_pos b (by linarith [hr' j (neg_lt_neg h)]))

theorem prescribe {C : Type} (hu : Function.Injective u) (w : S → C) :
    ∃ P : C → Polynomial ℤ, ∀ i d, d ≠ w i → value (P d) (u i) < value (P (w i)) (u i) := by
  classical
  choose p hp hh using isolate u hu
  let T (c : C) := univ.filter fun j => w j = c
  let P (c : C) := -(∏ j ∈ T c, p j)
  have e (c : C) (i : S) : value (P c) (u i) = -(∏ j ∈ T c, value (p j) (u i)) := by
    simp only [value,P,Polynomial.eval₂_neg,Polynomial.eval₂_finsetProd]
  refine ⟨P,fun i d hd => ?_⟩
  rw [e,e,neg_lt_neg_iff]
  apply lt_trans _ (show 0 < ∏ j ∈ T d, value (p j) (u i) from
    prod_pos fun j hj => hh j i (by rintro rfl; exact hd (mem_filter.mp hj).2.symm))
  rw [← prod_erase_mul _ _ (show i ∈ T (w i) by simp [T])]
  exact mul_neg_of_pos_of_neg
    (prod_pos fun j hj => hh j i (mem_erase.mp hj).1.symm) (hp i)

end Covers.Product.Column
