import GridCap
noncomputable section
open Finset Real
namespace Mass.Flat
variable {r n : ℕ}

abbrev Sets (n : ℕ) := Finset (Finset (Fin n))

def inc (B : Sets n) (P : Finset (Fin n) → ℝ) (i : Fin n) :=
  ∑ s ∈ B, if i ∈ s then P s else 0

structure Mix (A : Mat r n) (v : Fin n → ℝ) where
  J : Finset (Fin n)
  B : Sets n
  P : Finset (Fin n) → ℝ
  bases_sub : B ⊆ bases A
  common : ∀ s ∈ B, J ⊆ s
  nn : ∀ s, 0 ≤ P s
  total : ∑ s ∈ B, P s = 1
  light : ∀ i, i ∉ J → 2 * inc B P i ≤ 1
  weight : ∀ s, (gram A v).det * P s ≤ 2^J.card * ∏ i ∈ s, v i

theorem chooseMix {A : Mat r n} {v : Fin n → ℝ} (tu : A.IsTotallyUnimodular)
    (hv : ∀ i, 0 ≤ v i) (hd : 0 < (gram A v).det) : Nonempty (Mix A v) := by
  let B (J : Finset (Fin n)) := (bases A).filter fun s => J ⊆ s
  let w (s : Finset (Fin n)) := ∏ i ∈ s, v i
  let D (J : Finset (Fin n)) := ∑ s ∈ B J, w s
  obtain ⟨J,_,mx⟩ := exists_max_image (univ : Sets n)
    (fun J => (2:ℝ)^J.card * D J) univ_nonempty
  have m0 : (gram A v).det ≤ 2^J.card * D J := by
    simpa [gramSum tu,D,B,w] using mx ∅ (mem_univ _)
  have pos : 0 < D J := pos_of_mul_pos_right (hd.trans_le m0) (by positivity)
  refine ⟨J,B J,fun s => w s / D J,filter_subset _ _,fun _ hs => (mem_filter.mp hs).2,
    fun s => div_nonneg (prod_nonneg fun i _ => hv i) pos.le,?_,?_,?_⟩
  · rw [← sum_div]; exact div_self pos.ne'
  · intro i hi
    have e := mx (insert i J) (mem_univ _)
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc] at e
    have g := le_of_mul_le_mul_left e (by positivity : 0 < (2:ℝ)^J.card)
    have eq : B (insert i J) = (B J).filter (fun s => i ∈ s) := by
      ext s; simp [B,insert_subset_iff,and_assoc,and_comm,and_left_comm]
    have E : D (insert i J) = ∑ s ∈ B J, if i ∈ s then w s else 0 := by
      unfold D; rw [eq,sum_filter]
    rw [E] at g
    have eq2 (s : Finset (Fin n)) : (if i ∈ s then w s / D J else 0) = (if i ∈ s then w s else 0) / D J := by split <;> simp
    simp only [inc,eq2,← sum_div,← mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact g
  · intro s
    have pn : 0 ≤ w s / D J := div_nonneg (prod_nonneg fun i _ => hv i) pos.le
    refine (mul_le_mul_of_nonneg_right m0 pn).trans ?_
    rw [mul_assoc,mul_div_cancel₀ _ pos.ne']

namespace Mix
variable {A : Mat r n} {v : Fin n → ℝ} (m : Mix A v)
abbrev h := inc m.B m.P

theorem hn (i) : 0 ≤ m.h i :=
  sum_nonneg fun s _ => by split; exact m.nn _; exact le_rfl

theorem fixed (i) (hi : i ∈ m.J) : m.h i = 1 :=
  (sum_congr rfl fun s hs => if_pos (m.common s hs hi)).trans m.total

theorem trace : ∑ i, m.h i = r := by
  unfold h inc
  rw [sum_comm]
  calc
    _ = ∑ s ∈ m.B, (r:ℝ) * m.P s := by
      apply sum_congr rfl
      intro s hs
      rw [← sum_filter, show (univ.filter fun i => i ∈ s) = s by ext; simp,
        sum_const,nsmul_eq_mul,(mem_powersetCard.mp (mem_filter.mp (m.bases_sub hs)).1).2]
    _ = _ := by rw [← mul_sum,m.total,mul_one]

theorem average (f : Fin n → ℝ) (hn : ∀ i, 0 ≤ f i)
    (hl : ∀ i, i ∉ m.J → f i ≤ 1) (g : Fin n → ℝ) (gn : ∀ i, 0 ≤ g i)
    (ge : ∀ i, g i = if i ∈ m.J then f i else (f i ^ 2) ^ times (2*m.h i)) :
    ∏ i, f i ≤ ∑ s ∈ m.B, m.P s * ∏ i ∈ s, g i := by
  refine le_trans ?_ (geom_mean_le_arith_mean_weighted m.B m.P
    (fun s => ∏ i ∈ s, g i) (fun s _ => m.nn _) m.total (fun s _ => prod_nonneg fun i _ => gn i))
  calc
    _ ≤ ∏ i, (g i) ^ m.h i := by
      apply prod_le_prod (fun i _ => hn i)
      intro i _
      rw [ge]
      split
      · rename_i hi; rw [m.fixed i hi,rpow_one]
      · rename_i hi
        rw [← pow_mul,← rpow_natCast_mul (hn i)]
        have L : ((↑(2 * times (2*m.h i) : ℕ)):ℝ) * m.h i ≤ 1 := by
          push_cast
          linarith [timesLow (mul_nonneg zero_le_two (m.hn i))]
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp
          (hn i) (hl i hi) L (by simp)
    _ = _ := by
      have e (i) : g i ^ m.h i =
          ∏ s ∈ m.B, if i ∈ s then g i ^ m.P s else 1 := by
        unfold h inc
        rw [rpow_sum_of_nonneg (gn i) (fun s _ => by split <;> simp [m.nn])]
        apply prod_congr rfl
        intro s _
        split <;> simp
      simp_rw [e]
      rw [Finset.prod_comm]
      apply prod_congr rfl
      intro s _
      rw [← prod_filter,show (univ.filter fun i => i ∈ s) = s by ext; simp]
      exact finsetProd_rpow _ _ (fun i _ => gn i) _

end Mix
end Mass.Flat
