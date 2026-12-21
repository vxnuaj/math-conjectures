import ContinuousCharacters

noncomputable section
open Finset Matrix Real
open scoped Matrix ComplexConjugate
namespace Mass.Circle

theorem even {p : Law} (hp : p.finite) (k : ℕ) :
    (∫ t in (0:ℝ)..1, (‖cf p t‖^2)^k)^2 * (1 + 4*k*p.variance) ≤ 1 := by
  obtain ⟨l,u,h₁,h₂⟩ := Law.endpoints hp
  have H : SupportBox (fun _ : Fin (k+k) => p) (fun _ => l) (fun _ => u) :=
    ⟨fun _ => h₁,fun _ => h₂⟩
  let q := H.projected (signsTU k)
  have v : q.variance = 2*k*p.variance :=
    (H.projectedVar (signsTU k)).trans (signsVar k p)
  have fin : q.finite := by
    apply ((Icc (fun _ : Fin (k+k) => l) (fun _ => u)).image
      (fun x => (signs k *ᵥ x) 0)).finite_toSet.subset
    intro x hx
    by_contra e
    exact hx (H.outsideImage _ _ e)
  have cen : q.mean = ((0:ℤ):ℝ) := by
    rw [show q.mean = _ from H.projectedMean (signsTU k),mulVec,dotProduct,
      ← Equiv.sum_comp (finSumFinEquiv (m := k) (n := k)),Fintype.sum_sum_type]
    simp only [liftA,signs,map_apply,of_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]; simp
  have e : (∫ t in (0:ℝ)..1, (‖cf p t‖^2)^k) = q.p 0 := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    refine Eq.trans ?_ (inversion H (signs k))
    congr 1
    funext t
    rw [← Equiv.prod_comp (finSumFinEquiv (m := k) (n := k)), Fintype.prod_sum_type]
    simp only [signs,of_apply,Equiv.symm_apply_apply, Sum.elim_inl,Sum.elim_inr,
      Int.cast_one,Int.cast_neg,one_mul,neg_mul,conjCF hp,prod_const,card_univ,Fintype.card_fin,
      ← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [e]
  have b := centeredAtom fin 0 cen
  rw [v] at b
  convert b using 1
  ring

theorem fourier {p : Law} (hp : p.finite) (hv : 0 < p.variance)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    (∫ t in (0:ℝ)..1, ‖cf p t‖ ^ (1/h)) ≤ √(h/p.variance) := by
  obtain ⟨l,u,hl,hr⟩ := Law.endpoints hp
  have H : SupportBox (fun _ : Fin 1 => p) (fun _ => l) (fun _ => u) :=
    ⟨fun _ => hl,fun _ => hr⟩
  have cont : Continuous (cf p) := continuousCF H 0
  let k := times (2*h)
  have e : (↑(2*k) : ℝ) ≤ 1/h := by
    rw [le_div_iff₀ hh]
    push_cast
    nlinarith [timesLow (by positivity : 0 ≤ 2*h)]
  have he : 1 ≤ 4*k*h := by
    nlinarith [timesHigh (by positivity : 0 < 2*h) (by linarith)]
  refine le_trans (b := ∫ t in (0:ℝ)..1, (‖cf p t‖^2)^k) ?_ ?_
  · apply intervalIntegral.integral_mono_on zero_le_one
      ((cont.norm.rpow_const (p := 1/h) (fun _ => Or.inr (by positivity))).intervalIntegrable _ _)
      (((cont.norm.pow 2).pow k).intervalIntegrable _ _)
    intro t _
    rcases (norm_nonneg (cf p t)).eq_or_lt with ht|ht
    · rw [← ht, Real.zero_rpow (by positivity)]
      exact pow_nonneg (sq_nonneg _) k
    have E := Real.rpow_le_rpow_of_exponent_ge ht (normCF H 0 t) e
    rwa [Real.rpow_natCast,pow_mul] at E
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ hv]
  let M := ∫ t in (0:ℝ)..1, (‖cf p t‖^2)^k
  calc
    _ ≤ M^2*p.variance*(4*k*h) := le_mul_of_one_le_right (by positivity) he
    _ ≤ (M^2*(1 + 4*k*p.variance))*h := by nlinarith [mul_nonneg (sq_nonneg M) hh.le]
    _ ≤ h := mul_le_of_le_one_left hh.le (even hp k)

end Mass.Circle
