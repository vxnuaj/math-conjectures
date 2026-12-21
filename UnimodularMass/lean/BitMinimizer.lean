import BitPolynomials
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits
variable {ι : Type} [Fintype ι] {k : ℕ} {p : ι → ℝ}

def slice (ι : Type) [Fintype ι] (k : ℕ) : Set (ι → ℝ) :=
  Set.Icc 0 1 ∩ {p | ∑ i, p i = (k:ℝ)}

theorem extremal (hp : p ∈ slice ι k) :
    ∃ q ∈ slice ι k, IsMinOn (fun r => (bits r).coeff k) (slice ι k) q ∧
      ∀ r ∈ slice ι k, (bits r).coeff k ≤ (bits q).coeff k →
        ∑ i, r i ^ 2 ≤ ∑ i, q i ^ 2 := by
  have compact : IsCompact (slice ι k) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨r,hr,m⟩ := compact.exists_isMinOn ⟨p,hp⟩ (continuousBits k).continuousOn
  let S := slice ι k ∩ {q | (bits q).coeff k = (bits r).coeff k}
  have cs : IsCompact S := compact.inter_right (isClosed_eq (continuousBits _) continuous_const)
  obtain ⟨q,⟨hq,e⟩,mx⟩ := cs.exists_isMaxOn (f := fun q => ∑ i, q i ^ 2) ⟨r,hr,rfl⟩
    (by fun_prop)
  change (bits q).coeff k = (bits r).coeff k at e
  refine ⟨q,hq,fun x hx => e.le.trans (m hx),fun x hx a => ?_⟩
  exact mx ⟨hx,le_antisymm (a.trans_eq e) (m hx)⟩

/-- Shape of an extremal pair, with a tie broken by maximizing squared norm. -/
theorem pairLemma {x y t : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a+b = x+y →
      0 ≤ (a*b-x*y)*t ∧ ((a*b-x*y)*t ≤ 0 → a^2+b^2 ≤ x^2+y^2)) : x = y := by
  have neg : t < 0 := by
    by_contra! ht
    rcases le_total (x+y) 1 with e|e
    · have u := (h 0 (x+y) le_rfl zero_le_one (by positivity) e (by ring)).2
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) ht)
      nlinarith
    have u := (h 1 (x+y-1) zero_le_one le_rfl (by linarith) (by linarith) (by ring)).2
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]) ht)
    nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]
  have a : 0 ≤ (x+y)/2 := by positivity
  have b : (x+y)/2 ≤ 1 := by linarith
  have le := (h _ _ a b a b (by ring)).1
  by_contra ne
  exact (mul_neg_of_pos_of_neg (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)] :
    0 < (x+y)/2*((x+y)/2)-x*y) neg).not_ge le

theorem interiorEqual (hp : p ∈ slice ι k)
    (m : IsMinOn (fun r => (bits r).coeff k) (slice ι k) p)
    (mx : ∀ r ∈ slice ι k, (bits r).coeff k ≤ (bits p).coeff k →
        ∑ i, r i ^ 2 ≤ ∑ i, p i ^ 2)
    (i j : ι) (ai : 0 < p i) (bi : p i < 1) (aj : 0 < p j) (bj : p j < 1) :
    p i = p j := by
  classical
  by_cases e : j = i
  · simp [e]
  let S := (univ.erase i).erase j
  have sj : j ∈ univ.erase i := mem_erase.mpr ⟨e,mem_univ _⟩
  have sum2 (v : ι → ℝ) : ∑ x, v x = v i + v j + ∑ x ∈ S, v x := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ sj,add_assoc]
  have prod2 (v : ι → ℝ) : bits v = bit (v i) * bit (v j) * ∏ x ∈ S, bit (v x) := by
    rw [bits,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ sj,mul_assoc]
  apply pairLemma (t := (((X-1)^2 * ∏ x ∈ S, bit (p x)).coeff k)) ai bi aj bj
  intro a b a0 a1 b0 b1 eq
  let v (x) := if x = i then a else if x = j then b else p x
  have vi : v i = a := if_pos rfl
  have vj : v j = b := by simp [v,e]
  have other (x) (hx : x ∈ S) : v x = p x := by
    rw [show v x = _ from if_neg (mem_erase.mp (mem_erase.mp hx).2).1,if_neg (mem_erase.mp hx).1]
  have hv : v ∈ slice ι k := by
    refine ⟨⟨fun x => ?_,fun x => ?_⟩,?_⟩
    · change 0 ≤ v x
      unfold v; split_ifs <;> first | assumption | exact hp.1.1 x
    · change v x ≤ 1
      unfold v; split_ifs <;> first | assumption | exact hp.1.2 x
    change ∑ i, v i = (k:ℝ)
    rw [sum2 v,vi,vj,sum_congr rfl other,eq,← sum2]
    exact hp.2
  have d := twoChange k (∏ x ∈ S, bit (p x)) eq
  have same : ∏ x ∈ S, bit (v x) = ∏ x ∈ S, bit (p x) :=
    prod_congr rfl (fun x hx => by rw [other _ hx])
  rw [← prod2,← same,← vi,← vj,← prod2,vi,vj,same] at d
  rw [← d]
  refine ⟨sub_nonneg.mpr (m hv),fun le => ?_⟩
  have t := mx v hv (sub_nonpos.mp le)
  rw [sum2,sum2 (fun x => p x ^ 2),vi,vj,sum_congr (rfl : S = S)
    (g := fun x => p x ^ 2) (fun x hx => by rw [other _ hx])] at t
  exact le_of_add_le_add_right t

end Mass.Bits
