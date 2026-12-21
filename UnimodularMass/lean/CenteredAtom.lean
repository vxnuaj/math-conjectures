import Moments

noncomputable section
open Matrix Finset Real Filter
open scoped Matrix
namespace Mass
variable {r n N : ℕ}

theorem centeredAtom {p : Law} (hp : p.finite) (c : ℤ) (hc : p.mean = (c:ℝ)) :
    p.p c ^ 2 * (1 + 2*p.variance) ≤ 1 := by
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
  have e : firstMoment N f = firstMoment N g := by
    have E := hc
    unfold Law.mean at E
    rw [tsum_eq_sum (s := Icc (c-N) (c+N))
      (fun i hi => by rw [hN i hi, mul_zero]),splitInt] at E
    have a := congrArg (fun x => (c:ℝ)*x) norm
    simp only [f,g,firstMoment,tailMass, Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_sub,
      Int.cast_natCast,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_add,mul_sum,
      Nat.cast_zero,Int.cast_one,add_zero] at a E ⊢
    linarith
  obtain ⟨a,b⟩ := moments N f pf (spread f pf hf lf)
  obtain ⟨d,w⟩ := moments N g pg (spread g pg hg lg)
  have id : g 0 = f 0 := by simp [g,f]
  rw [id,← e] at d w
  have bnd : 4*(f 0 * firstMoment N f) ≤ 1 - f 0 ^ 2 := by
    rcases le_total (tailMass N f) (tailMass N g) with v|v
    · have t : 2*tailMass N f + f 0 ≤ 1 := by linarith
      nlinarith [sq_le_sq' (show -1 ≤ 2*tailMass N f + f 0 by
        have ht : 0 ≤ tailMass N f := sum_nonneg fun i _ => pf _
        linarith [pf 0]) t]
    · have t : 2*tailMass N g + f 0 ≤ 1 := by linarith
      nlinarith [sq_le_sq' (show -1 ≤ 2*tailMass N g + f 0 by
        have ht : 0 ≤ tailMass N g := sum_nonneg fun i _ => pg _
        linarith [pf 0]) t]
  have vv : f 0 * p.variance ≤ 2 * firstMoment N f := by
    rw [v,e,sub_self,zero_pow (by decide : 2 ≠ 0), sub_zero]
    linarith [congrArg (fun x => x * firstMoment N f) norm]
  rw [← show f 0 = p.p c by simp [f]]
  nlinarith [mul_le_mul_of_nonneg_left vv (pf 0)]

theorem evenMoment {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (i : Fin n) (k : ℕ) : ∀ᶠ N in atTop,
    (moment N (p i) (l i) (u i) k)^2 * (4*k*(p i).variance) ≤ 1 := by
  have H : SupportBox (fun _ : Fin (k+k) => p i) (fun _ => l i) (fun _ => u i) :=
    ⟨fun _ => h.site i,fun _ => h.outside i⟩
  let q := H.projected (signsTU k)
  have v : q.variance = 2*k*(p i).variance :=
    (H.projectedVar (signsTU k)).trans (signsVar k (p i))
  have fin : q.finite := by
    apply ((Icc (fun _ : Fin (k+k) => l i) (fun _ => u i)).image
      (fun x => (signs k *ᵥ x) 0)).finite_toSet.subset
    intro x hx
    by_contra e
    exact hx (H.outsideImage _ _ e)
  have cen : q.mean = ((0:ℤ):ℝ) := by
    rw [show q.mean = _ from H.projectedMean (signsTU k),mulVec,dotProduct,
      ← Equiv.sum_comp (finSumFinEquiv (m := k) (n := k)),Fintype.sum_sum_type]
    simp only [liftA,signs,map_apply,of_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]; simp
  filter_upwards [inversion H (signs k)] with N hN
  have E : moment N (p i) (l i) (u i) k = q.p 0 := by
    rw [moment, div_eq_iff (by positivity),mul_comm]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
    rw [pow_one] at hN
    refine Eq.trans ?_ hN
    symm
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (R N))
    intro t
    rw [transformProd H]
    exact signsProd k (p i) (l i) (u i) t
  rw [E]
  have b := centeredAtom fin 0 cen
  rw [v] at b
  linarith [sq_nonneg (q.p 0)]

end Mass
