import CenteredAtom

noncomputable section
open Finset Real
namespace Mass

/-- The two-tail sharpening, with actual left and right probabilities at the atom.
The moment reduction adapts the one used for `finiteAtom`. -/
theorem tailEstimate {p : Law} (hp : p.finite) {c : ℤ} (h : 0 < p.p c) :
    (p.p c)^2 * p.variance ≤ 1-p.p c -
      2 * (∑' i : ℤ, if i < c then p.p i else 0) * (∑' i : ℤ, if c < i then p.p i else 0) := by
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
  have L : (∑' i : ℤ, if i < c then p.p i else 0) = tailMass N g := by
    rw [tsum_eq_sum (s := Icc (c - N) (c + N)) (fun i hi => by simp [hN i hi]), splitInt]
    simp [g, tailMass, show ∀ j : ℕ, ¬(↑j + 1 < (0:ℤ)) by intros; omega, show ∀ j : ℕ, c - (↑j + 1) < c by intros; omega]
  have R : (∑' i : ℤ, if c < i then p.p i else 0) = tailMass N f := by
    rw [tsum_eq_sum (s := Icc (c - N) (c + N)) (fun i hi => by simp [hN i hi]), splitInt]
    simp [f, tailMass, show ∀ j : ℕ, ¬ c < c - (↑j + 1) by intros; omega]
  rw [L,R]
  convert a using 1
  ring

theorem atomBound (p : Law) (hv : 0 < p.variance) (c : ℤ) :
    p.p c ≤ 1 / √p.variance := by
  rw [le_div_iff₀ (sqrt_pos.mpr hv)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow, mul_pow, sq_sqrt hv.le]
  exact (atomVariance p c).trans (sub_le_self _ (p.nonneg _))

theorem symmetricBound {p : Law} (hp : p.finite) (even : ∀ i, p.p (-i) = p.p i) :
    p.p 0 ≤ 1 / √(1 + 2*p.variance) := by
  have hm : p.mean = 0 := by
    unfold Law.mean
    have hh := (Equiv.neg ℤ).tsum_eq (fun i : ℤ => (i:ℝ)*p.p i)
    simp only [Equiv.neg_apply,Int.cast_neg,even,neg_mul,tsum_neg] at hh
    linarith
  have hv := p.vnn
  rw [le_div_iff₀ (by positivity : 0 < √(1 + 2*p.variance))]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,mul_pow,sq_sqrt (by positivity)]
  exact centeredAtom hp 0 (by simpa)
end Mass
