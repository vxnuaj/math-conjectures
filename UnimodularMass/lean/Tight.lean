import Witness

noncomputable section
open Finset Real Filter
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ}

theorem meanLimit {ι : Type} {f : ℕ → ι → ℝ} {q x : ι → ℝ} {C : ℕ → ℝ} {B : ℝ}
    (hn : ∀ k i, 0 ≤ f k i)
    (prob : ∀ k, HasSum (f k) 1)
    (lim : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (q i)))
    (qs : HasSum q 1)
    (m : ∀ k, HasSum (fun i => x i * f k i) 0)
    (v : ∀ k, ∃ b ≤ C k, HasSum (fun i => x i^2 * f k i) b)
    (cl : Tendsto C atTop (𝓝 B)) :
    HasSum (fun i => x i * q i) 0 ∧ ∃ b ≤ B, HasSum (fun i => x i^2 * q i) b := by
  obtain ⟨V,hV,H⟩ := seriesLimit (fun k i => mul_nonneg (sq_nonneg (x i)) (hn k i))
    v (fun i => (lim i).const_mul (x i ^ 2)) cl
  refine ⟨?_,V,hV,H⟩
  have qn (i) : 0 ≤ q i := ge_of_tendsto (lim i) (Eventually.of_forall fun k => hn k i)
  have sm : Summable (fun i => x i * q i) := by
    apply Summable.of_norm_bounded (H.summable.add qs.summable)
    intro i
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (qn i)]
    have e : |x i| ≤ x i^2 + 1 := by
      nlinarith [sq_nonneg (|x i|-1),sq_abs (x i)]
    simpa [add_mul] using mul_le_mul_of_nonneg_right e (qn i)
  let M := ∑' i, x i * q i
  have ub (d : ℝ) : d * M ≤ B - V := by
    let G (w : ι → ℝ) (i : ι) := x i^2 * w i + d * (x i * w i) + d^2 * w i
    have g (k i) : 0 ≤ G (f k) i := by
      have e : 0 ≤ x i^2 + d*x i + d^2 := by nlinarith [sq_nonneg (x i + d)]
      unfold G
      nlinarith only [mul_nonneg e (hn k i)]
    have u (k) : ∃ b ≤ C k + d^2, HasSum (G (f k)) b := by
      obtain ⟨b,le,s⟩ := v k
      refine ⟨b+d^2,by linarith,?_⟩
      simpa only [mul_zero,add_zero,mul_one,G] using
        (s.add ((m k).mul_left d)).add ((prob k).mul_left (d^2))
    have L (i) : Tendsto (fun k => G (f k) i) atTop (𝓝 (G q i)) :=
      (((lim i).const_mul _).add (((lim i).const_mul _).const_mul _)).add ((lim i).const_mul _)
    obtain ⟨b,hb,s⟩ := seriesLimit g u L (cl.add_const (d^2))
    have eq : b = V + d * M + d^2 * 1 := s.unique
      ((H.add (sm.hasSum.mul_left d)).add (qs.mul_left (d^2)))
    linarith
  suffices e : M = 0 by rw [← e]; exact sm.hasSum
  by_contra e
  have g := ub ((B-V+1)/M)
  rw [div_mul_cancel₀ _ e] at g
  linarith

theorem probabilityLimit {f : ℕ → Vec n → ℝ} {q : Vec n → ℝ} {z : Param n}
    {C : ℕ → Param n} {B : Param n}
    (hn : ∀ k x, 0 ≤ f k x)
    (prob : ∀ k, HasSum (f k) 1)
    (lim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (q x)))
    (v : ∀ k i, ∃ b ≤ C k i, HasSum (fun x => ((x i:ℝ)-z i)^2 * f k x) b)
    (cl : ∀ i, Tendsto (fun k => C k i) atTop (𝓝 (B i))) :
    HasSum q 1 := by
  obtain ⟨P,hP,H⟩ := seriesLimit hn (fun k => ⟨1,le_rfl,prob k⟩) lim tendsto_const_nhds
  have qn (x) := ge_of_tendsto (lim x) (Eventually.of_forall fun k => hn k x)
  have e (R : ℝ) (hr : 0 < R) : R ≤ R * P + ∑ i, B i := by
    let s : Finset (Vec n) := Icc (fun i => ⌈z i - √R⌉) (fun i => ⌊z i + √R⌋)
    have g (k) : R ≤ R * ∑ x ∈ s, f k x + ∑ i, C k i := by
      choose V hV u using v k
      let w := fun x => if x ∈ s then f k x else 0
      have sw : HasSum w (∑ x ∈ s, f k x) := by
        convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := w) (s := s)
          (fun x hx => if_neg hx) using 1
        exact sum_congr rfl fun x hx => (if_pos hx).symm
      have U := hasSum_sum (s := univ) (f := fun i x => ((x i:ℝ)-z i)^2 * f k x)
        (a := V) (fun i _ => u i)
      refine le_trans ?_ (add_le_add_right (sum_le_sum fun i _ => hV i) _)
      have sm := (prob k).mul_left R
      rw [mul_one] at sm
      refine hasSum_le ?_ sm ((sw.mul_left R).add U)
      intro x
      have pos (i : Fin n) := mul_nonneg (sq_nonneg ((x i:ℝ)-z i)) (hn k x)
      by_cases hx : x ∈ s
      · simpa only [w,if_pos hx] using le_add_of_nonneg_right (a := R * f k x)
          (sum_nonneg fun i _ => pos i)
      have bad : ∃ i, R ≤ ((x i:ℝ)-z i)^2 := by
        by_contra! ha
        apply hx
        apply Fintype.mem_piFinset.mpr
        intro i
        have a := abs_lt.mp (lt_sqrt_of_sq_lt (by simpa using ha i : |(x i:ℝ)-z i|^2 < R))
        rw [mem_Icc,Int.ceil_le,Int.le_floor]
        constructor <;> linarith
      obtain ⟨i,hi⟩ := bad
      simp only [w,if_neg hx,mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_right hi (hn k x)).trans
        (single_le_sum (f := fun j => ((x j:ℝ)-z j)^2 * f k x) (fun j _ => pos j) (mem_univ i))
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
      ((H.summable.sum_le_tsum s fun x _ => qn x).trans H.tsum_eq.le) hr.le) _)
    exact ge_of_tendsto (((tendsto_finsetSum s (fun x _ => lim x)).const_mul R).add
      (tendsto_finsetSum univ (fun i _ => cl i))) (Eventually.of_forall g)
  suffices h : P = 1 by rwa [← h]
  by_contra h
  have d : 0 < 1-P := sub_pos.mpr (hP.lt_of_ne h)
  let R := (|∑ i, B i|+1)/(1-P)
  have a := e R (by unfold R; positivity)
  have E : R * (1-P) = _ := div_mul_cancel₀ _ d.ne'
  linarith [le_abs_self (∑ i,B i)]
end Mass
