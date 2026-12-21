import MeanBox
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ}

def mulExp (f : ℤ → ℝ) (a : ℝ) (k : ℤ) := f k * exp (a*k)

theorem expSite {f : ℤ → ℝ} {l u : ℤ} (s : Site f l u) (a : ℝ) :
    Site (mulExp f a) l u := by
  refine ⟨fun k hl hu => mul_pos (s.pos _ hl hu) (exp_pos _),fun k hl hu => ?_⟩
  simp only [mulExp,mul_pow,mul_mul_mul_comm (f _) (exp _) (f _) _,← exp_add,← exp_nat_mul]
  push_cast
  rw [show a*((k:ℝ)-1)+a*((k:ℝ)+1) = 2*(a*k) by ring]
  exact mul_le_mul_of_nonneg_right (s.lc k hl hu) (exp_pos _).le

theorem normalize {f : ℤ → ℝ} {l u : ℤ} (s : Site f l u) (e : l ≤ u) :
    ∃ (p : Law) (z : ℝ), 0 < z ∧ Site p.p l u ∧
      (∀ k, k ∉ Icc l u → p.p k = 0) ∧ (∀ k ∈ Icc l u, p.p k = f k / z) := by
  let z := ∑ k ∈ Icc l u, f k
  have hz : 0 < z := sum_pos (fun k hk => s.pos _ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
    (nonempty_Icc.mpr e)
  let g (k) := if k ∈ Icc l u then f k / z else 0
  have good (k) (hk : k ∈ Icc l u) : 0 < g k := by
    rw [show g k = _ from if_pos hk]
    exact div_pos (s.pos _ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) hz
  have ng (k) : 0 ≤ g k := by
    by_cases h : k ∈ Icc l u
    · exact (good k h).le
    · exact le_of_eq (if_neg h).symm
  have lc (k) : g (k-1)*g (k+1) ≤ g k ^ 2 := by
    by_cases a : k-1 ∈ Icc l u
    · by_cases b : k+1 ∈ Icc l u
      · have e := mem_Icc.mp a
        have d := mem_Icc.mp b
        have c : k ∈ Icc l u := mem_Icc.mpr (by omega)
        simp only [g,if_pos a,if_pos b,if_pos c,div_mul_div_comm,div_pow,← sq]
        exact div_le_div_of_nonneg_right (s.lc _ (by omega) (by omega)) (sq_nonneg _)
      rw [show g (k+1) = 0 from if_neg b,mul_zero]; exact sq_nonneg _
    rw [show g (k-1) = 0 from if_neg a,zero_mul]; exact sq_nonneg _
  have prob : HasSum g 1 := by
    have e : ∑ k ∈ Icc l u, g k = 1 := by
      rw [sum_congr rfl (g := fun k => f k / z) fun k hk => if_pos hk,← sum_div]
      exact div_self hz.ne'
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
  have inter (i j k : ℤ) (a : i ≤ j) (b : j ≤ k) (hi : 0 < g i) (hk : 0 < g k) : 0 < g j := by
    have m (x) (h : 0 < g x) : x ∈ Icc l u := by
      by_contra t
      exact h.ne' (if_neg t)
    exact good _ (mem_Icc.mpr ⟨(mem_Icc.mp (m _ hi)).1.trans a,b.trans (mem_Icc.mp (m _ hk)).2⟩)
  have second : Summable fun k : ℤ => (k:ℝ)^2 * g k :=
    summable_of_ne_finset_zero (s := Icc l u) fun k hk => by rw [show g k = 0 from if_neg hk,mul_zero]
  exact ⟨⟨g,ng,prob,inter,lc,second⟩,z,hz,⟨fun i a b => good i (mem_Icc.mpr ⟨a,b⟩),
    fun i _ _ => lc i⟩,fun k hk => if_neg hk,fun k hk => if_pos hk⟩

theorem tiltProduct {A : Mat r n} {l u : Vec n} {w : Fin n → ℤ → ℝ}
    (s : ∀ i, Site (w i) (l i) (u i)) (le : l ≤ u) (b : Vec r) (a : Param r) :
    ∃ (p : Fin n → Law) (Z : ℝ), 0 < Z ∧ SupportBox p l u ∧
      ∀ x ∈ Icc l u, raw A w b a x = joint p x * Z := by
  let c := a ᵥ* liftA A
  choose p z pos good off eq using fun i => normalize (expSite (s i) (c i)) (le i)
  have pn := prod_pos (s := univ) fun i _ => pos i
  refine ⟨p,(∏ i, z i)/exp (a ⬝ᵥ liftV b),div_pos pn (exp_pos _),⟨good,off⟩,fun x hx => ?_⟩
  have E : joint p x = (∏ i, mulExp (w i) (c i) (x i)/z i) :=
    prod_congr rfl fun i _ => eq i _ (mem_Icc.mpr ⟨(mem_Icc.mp hx).1 i,(mem_Icc.mp hx).2 i⟩)
  rw [E,prod_div_distrib,div_mul_div_comm,mul_comm _ (∏ i,z i),mul_div_mul_left _ _ pn.ne']
  simp only [mulExp,prod_mul_distrib,← Real.exp_sum,raw,out,dotProduct_sub,Real.exp_sub,
    ← mul_div_assoc,wt]
  rw [show ∑ i, c i * (x i:ℝ) = a ⬝ᵥ liftV (A *ᵥ x) by
    rw [← liftAction,dotProduct_mulVec]; rfl]

end Mass.Counting
