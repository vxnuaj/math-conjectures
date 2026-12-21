import ConvexOrder

noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass
variable {n r : ℕ}

open Trunc in
theorem dominatedApprox (p : Law) : ∃ f : ℕ → Law,
    (∀ k, (Function.support (f k).p).Finite) ∧ (∀ k, (f k).mean = p.mean) ∧
    (∀ x, Tendsto (fun k => (f k).p x) atTop (𝓝 (p.p x))) ∧
    Tendsto (fun k => (f k).variance) atTop (𝓝 p.variance) ∧
    ∀ k x, (f k).p x ≤ 4 * p.p x := by
  by_cases hv : 0 < p.variance
  · obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventuallyGood p hv).and
      ((zLim p hv).eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)))
    let g (k : ℕ) := hK (k+K) (Nat.le_add_left _ _)
    refine ⟨fun k => law (g k).1 (lt_trans (by norm_num : (0:ℝ) < 1/2) (g k).2), fun k => normFinite p _, fun k => meanLaw _ _, ?_, ?_, ?_⟩
    · intro i
      have h := ((rawLim p hv i).div (zLim p hv) one_ne_zero).comp (tendsto_add_atTop_nat K)
      rw [div_one] at h
      exact h
    · simp_rw [varLaw]
      have h := ((weightedLim p hv).div (zLim p hv) one_ne_zero).comp (tendsto_add_atTop_nat K)
      rw [div_one] at h
      exact h
    · intro k i
      apply (div_le_iff₀ (lt_trans (by norm_num : (0:ℝ) < 1/2) (g k).2)).mpr
      nlinarith [((g k).1.rawBounds i).2, mul_le_mul_of_nonneg_left (g k).2.le (p.nonneg i)]
  · exact ⟨fun _ => p, fun _ => degenerate p hv, fun _ => rfl,
      fun _ => tendsto_const_nhds, tendsto_const_nhds, fun _ i => by linarith [p.nonneg i]⟩


theorem orderedWitness {A : Mat r n} (tu : A.IsTotallyUnimodular) {p : Fin n → Law}
    {b : Vec r} (hb : Central A p b) : ∃ q, Witness A p b q ∧
    (∃ d ≤ sharpCost A p, HasSum (fun x => relative (q x) (joint p x)) d) ∧ MarginalOrder p q := by
  choose f finite eq atoms vars dom using fun i => dominatedApprox (p i)
  let g (k : ℕ) (i : Fin n) := f i k
  have H (k) : Central A (g k) b := by
    unfold Central
    simp only [g,eq]
    exact hb
  choose w cx kl hw using fun k => finiteOrdered tu (fun i => finite i k) (H k)
  have bd (k) : w k ∈ Set.Icc (0 : Vec n → ℝ) 1 := by
    refine ⟨(hw k).nonneg,fun x => ?_⟩
    exact ((hw k).prob.summable.le_tsum x (fun y _ => (hw k).nonneg y)).trans
      (hw k).prob.tsum_eq.le
  obtain ⟨q,_,φ,hφ,Hq⟩ := isCompact_Icc.tendsto_subseq bd

  have zero (i : Fin n) (k : ℕ) (x : ℤ) (z : (p i).p x = 0) : (f i k).p x = 0 :=
    le_antisymm ((dom i k x).trans (by rw [z,mul_zero])) ((f i k).nonneg x)
  have hq : Witness A p b q := closeWitness (f := g ∘ φ) (w := w ∘ φ) (fun k => hw (φ k))
    (fun k i => eq i _) (fun i x => (atoms i x).comp hφ.tendsto_atTop)
    (fun i => (vars i).comp hφ.tendsto_atTop) (fun k i => zero i _)
    (tendsto_pi_nhds.mp Hq)
  refine ⟨q,hq,?_,?_⟩
  · refine entropyLimit (g := fun k => joint (g (φ k))) (f := w ∘ φ)
      (C := fun k => sharpCost A (g (φ k))) hq.prob (normalized p)
      (fun k => (hw _).nonneg) (fun k => nn _) (fun k => (hw _).ac) ?_
      (fun k => (hw _).prob) (fun k => normalized _) (tendsto_pi_nhds.mp Hq)
      (fun x => tendsto_finsetProd _ fun i _ => (atoms i (x i)).comp hφ.tendsto_atTop)
      (fun k => kl _) ?_
    · intro k x hx
      obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
      exact prod_eq_zero hi (zero i _ _ he)
    · exact ((((detLimit A p g vars).comp hφ.tendsto_atTop).log
        (detPositive A p).ne').add_const _).div_const _

  intro i G hG nn v hv
  let c (k : ℕ) := ∑' t : ℤ, G t * (f i k).p t
  have bnd (k : ℕ) (t : ℤ) : ‖G t * (f i k).p t‖ ≤ 4 * (G t * (p i).p t) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nn t) ((f i k).nonneg t)),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dom i k t) (nn t)
  have lim : Tendsto c atTop (𝓝 v) := by
    rw [← hv.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence (hv.summable.mul_left 4)
      (fun t => (atoms i t).const_mul (G t)) (Eventually.of_forall bnd)
  have sm (k : ℕ) : Summable (fun t : ℤ => G t * (f i k).p t) :=
    Summable.of_norm_bounded (hv.summable.mul_left 4) (bnd k)
  exact seriesLimit (f := fun k x => G (x i) * w (φ k) x)
    (fun k x => mul_nonneg (nn _) ((hw _).nonneg _))
    (fun k => cx (φ k) i G hG nn _ (sm _).hasSum)
    (fun x => (tendsto_pi_nhds.mp Hq x).const_mul (G (x i))) (lim.comp hφ.tendsto_atTop)

theorem convexLocal {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law)
    (b : Vec r) (hb : Central A p b) :
    ∃ q, Witness A p b q ∧ MarginalOrder p q ∧
      ∃ d, HasSum (fun x => relative (q x) (joint p x)) d ∧
        -log (mass A p b) ≤ d ∧ d ≤ sharpCost A p := by
  obtain ⟨q,h,⟨d,hd,hs⟩,hc⟩ := orderedWitness tu hb
  exact ⟨q,h,hc,d,hs,entropyFloor h (massPositive tu hb) hs,hd⟩

theorem centralSharp {A : Mat r n} (tu : A.IsTotallyUnimodular) (p : Fin n → Law)
    (b : Vec r) (hb : Central A p b) :
    1 / (√constant)^r / √(S A p).det ≤ mass A p b := by
  obtain ⟨_,_,_,_,_,hd,hc⟩ := convexLocal tu p b hb
  have ha := hd.trans hc
  have hD := detPositive A p
  have hC : 0 < constant := by unfold constant; positivity
  apply (log_le_log_iff (by positivity) (massPositive tu hb)).mp
  rw [log_div (by positivity) (by positivity),log_div one_ne_zero (by positivity),log_one,
    log_pow,log_sqrt hC.le,log_sqrt hD.le]
  unfold sharpCost at ha
  linarith
end Mass
