import Weighted

noncomputable section
open Finset Filter Real
open scoped Topology
namespace Mass

theorem splitInt (c : ℤ) (N : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ Icc (c-N) (c+N), f i =
      f c + ∑ j ∈ range N, f (c+↑(j+1)) + ∑ j ∈ range N, f (c-↑(j+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have box : Icc (c - ↑(N+1)) (c + ↑(N+1)) =
        insert (c-↑(N+1)) (insert (c+↑(N+1)) (Icc (c-N) (c+N))) := by
      ext; simp only [mem_Icc,mem_insert]; omega
    rw [box, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ, sum_range_succ]
    ring

def Law.finite (p : Law) := (Function.support p.p).Finite

theorem Law.cover {p : Law} (hp : p.finite) (c : ℤ) :
    ∃ N : ℕ, ∀ i ∉ Icc (c - N) (c + N), p.p i = 0 := by
  obtain ⟨a,ha⟩ := hp.bddBelow
  obtain ⟨b,hb⟩ := hp.bddAbove
  refine ⟨(c-a).toNat + (b-c).toNat, ?_⟩
  intro i hi
  by_contra e
  have u : a ≤ i := ha (show i ∈ Function.support p.p from e)
  have v : i ≤ b := hb (show i ∈ Function.support p.p from e)
  rw [mem_Icc] at hi
  omega

theorem shiftedVariance (p : Law) (c : ℝ) :
    p.variance = (∑' i : ℤ, ((i:ℝ)-c)^2 * p.p i) -
      (∑' i : ℤ, ((i:ℝ)-c)*p.p i)^2 := by
  have e : HasSum (fun i : ℤ => ((i:ℝ)-c) * p.p i) (p.mean-c) := by
    simpa only [sub_mul,mul_one] using
      (show HasSum (fun i : ℤ => (i:ℝ)*p.p i) p.mean from (integrability p).1.hasSum).sub
        (p.prob.mul_left c)
  have s : HasSum (fun i : ℤ => ((i:ℝ)-c)^2 * p.p i) (p.variance+(p.mean-c)^2) := by
    have a := ((Trunc.varianceSum p).add ((Trunc.centered p).mul_left (2*(p.mean-c)))).add
      (p.prob.mul_left ((p.mean-c)^2))
    rw [mul_zero, add_zero, mul_one] at a
    convert a using 1
    funext i
    unfold Trunc.m1 Trunc.m2 Trunc.x
    ring
  rw [e.tsum_eq,s.tsum_eq,add_sub_cancel_right]

theorem finiteAtom {p : Law} (hp : p.finite) (c : ℤ) :
    (p.p c)^2 * p.variance ≤ 1-p.p c := by
  rcases (p.nonneg c).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨N,hN⟩ := Law.cover hp c
  let f : ℕ → ℝ := fun i => p.p (c+i)
  let g : ℕ → ℝ := fun i => p.p (c-i)
  have pf : ∀ i, 0 ≤ f i := fun _ => p.nonneg _
  have pg : ∀ i, 0 ≤ g i := fun _ => p.nonneg _
  have hf : ∀ i j, i ≤ j → 0 < f j → 0 < f i := by
    intro i j hij hj
    exact p.interval c (c+i) (c+j) (by omega) (by omega) h hj
  have hg : ∀ i j, i ≤ j → 0 < g j → 0 < g i := by
    intro i j hij hj
    exact p.interval (c-j) (c-i) c (by omega) (by omega) hj h
  have lf (i : ℕ) : f i * f (i+2) ≤ f (i+1)^2 := by
    have a := p.lc (c + ↑(i+1))
    rw [show c + ↑(i+1) - 1 = c + ↑i by omega,
      show c + ↑(i+1) + 1 = c + ↑(i+2) by omega] at a
    exact a
  have lg (i : ℕ) : g i * g (i+2) ≤ g (i+1)^2 := by
    have a := p.lc (c - ↑(i+1))
    rw [show c - ↑(i+1) - 1 = c - ↑(i+2) by omega,
      show c - ↑(i+1) + 1 = c - ↑i by omega, mul_comm] at a
    exact a
  have norm : f 0 + tailMass N f + tailMass N g = 1 := by
    have a := p.prob.tsum_eq
    rw [tsum_eq_sum hN,splitInt] at a
    simpa [f,g,tailMass] using a
  have v : p.variance =
      secondMoment N f + secondMoment N g - (firstMoment N f - firstMoment N g)^2 := by
    rw [shiftedVariance p c, tsum_eq_sum (s := Icc (c-N) (c+N))
      (fun i hi => by rw [hN i hi, mul_zero]), tsum_eq_sum (s := Icc (c-N) (c+N))
      (fun i hi => by rw [hN i hi, mul_zero]),splitInt,splitInt]
    simp only [secondMoment, firstMoment, f, g, Int.cast_add, Int.cast_sub, Int.cast_natCast,
      sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, add_sub_cancel_left,
      sub_right_comm (c:ℝ) _ (c:ℝ), zero_sub, neg_sq, neg_mul, sum_neg_distrib,
      Nat.cast_add, Nat.cast_one]
    ring_nf
  have a := atom N f g pf pg hf hg lf lg (by simp [f,g]) (by simpa [f]) norm
  rw [← v,show f 0 = p.p c by simp [f]] at a
  exact a.trans (sub_le_self _ (mul_nonneg
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => pf _)) (sum_nonneg fun i _ => pg _)))

theorem atomVariance (p : Law) (c : ℤ) : (p.p c)^2 * p.variance ≤ 1-p.p c := by
  obtain ⟨q,hq,_,h,v⟩ := approximation p
  exact le_of_tendsto_of_tendsto (((h c).pow 2).mul v) (tendsto_const_nhds.sub (h c))
    (Eventually.of_forall fun N => finiteAtom (p := q N) (hq N) c)


end Mass
