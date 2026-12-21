import ProjectedEntropy

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
open Discrete
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r} {q : Vec n → ℝ}

def supportIntervals (p : Fin n → Law) (i : Fin n) := {k | 0 < (p i).p k}

theorem supportIntervalsBox (p : Fin n → Law) (i : Fin n) :
    (supportIntervals p i).OrdConnected :=
  ⟨fun {_} h {_} g _ k => (p i).interval _ _ _ k.1 k.2 h g⟩

theorem centeredSquare (a : ℝ) : ConvexOn ℝ Set.univ (fun x => (x-a)^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ c d hc hd e
  simp only [smul_eq_mul]
  have u := mul_nonneg (mul_nonneg hc hd) (sq_nonneg (x-y))
  have eq : d = 1-c := by linarith
  rw [eq] at u ⊢
  linarith

theorem fromOrder (hq : First q) (m : avg q = means p) (c : convexOrder (joint p) q) :
    (∀ i, HasSum (fun x => Trunc.x (p i) (x i) * q x) 0) ∧
      (∀ i, ∃ v ≤ (p i).variance, HasSum (fun x => Trunc.x (p i) (x i)^2 * q x) v) := by
  constructor
  · intro i
    have e : HasSum (fun x => (x i:ℝ) * q x) ((p i).mean) := by
      rw [← show avg q i = (p i).mean from congrFun m i]
      exact (hq.coord i).hasSum
    simpa only [Trunc.x,sub_mul,mul_one,sub_self] using e.sub (hq.norm.mul_left (p i).mean)
  · intro i
    exact c i _ (centeredSquare (p i).mean) _ (jointSum p i _ (Trunc.varianceSum _))

theorem onFiberCost (hq : First q) (ac : ∀ x, joint p x = 0 → q x = 0)
    (s : ∀ x, A *ᵥ x ≠ b → q x = 0)
    {d : ℝ} (sum : HasSum (fun x => relative (q x) (joint p x)) d) :
    0 < mass A p b ∧ -log (mass A p b) ≤ d := by
  let P := mass A p b
  let f (x : Vec n) := if A *ᵥ x = b then joint p x else 0
  have fnn (x) : 0 ≤ f x := by unfold f; split <;> simp [nn]
  have fs : Summable f := (normalized p).summable.of_nonneg_of_le fnn
    (fun x => by unfold f; split <;> simp [nn])
  have nz : ∃ x, q x ≠ 0 := by
    by_contra! e
    have u := hq.norm.tsum_eq
    simp [e] at u
  obtain ⟨x,hx⟩ := nz
  have pos (y) (z : q y ≠ 0) : 0 < f y := by
    rw [show f y = joint p y by exact if_pos (Classical.byContradiction fun e => z (s y e))]
    exact (nn _ _).lt_of_ne fun e => z (ac y e.symm)
  have hp : 0 < P := fs.tsum_pos fnn x (pos x hx)
  refine ⟨hp,?_⟩
  have fe : HasSum f P := fs.hasSum
  have h : 1 - P/P ≤ d + log P * 1 := by
    apply hasSum_le _ (hq.norm.sub (fe.div_const P)) (sum.add (hq.norm.mul_left (log P)))
    intro y
    by_cases z : q y = 0
    · simpa only [z,relative,zero_mul,mul_zero,add_zero,zero_sub,neg_nonpos] using
        (div_nonneg (fnn y) hp.le)
    have v := pos y z
    have a := divergenceNN (hq.nn y) (div_pos v hp).le (fun e => ((div_pos v hp).ne' e).elim)
    rw [divergenceTerm,relative,log_div z (div_pos v hp).ne',log_div v.ne' hp.ne'] at a
    have g : f y = joint p y := if_pos (Classical.byContradiction fun e => z (s y e))
    rw [relative,← g,log_div z v.ne']
    linarith
  rw [div_self hp.ne'] at h
  change -log P ≤ d
  linarith

/-- Product-law consequence for an arbitrary box-integral central fiber.
The same output controls divergence, all coordinate comparisons and entropy. -/
theorem intrinsic (hi : intervalIntegral A (supportIntervals p) b)
    (hb : Central A p b) :
    0 < mass A p b ∧
    ∃ q, First q ∧ (∀ x, A *ᵥ x ≠ b → q x = 0) ∧ (∀ x, joint p x = 0 → q x = 0) ∧
      avg q = means p ∧ convexOrder (joint p) q ∧
      conditional A (joint p) - dimLoss (intervalDim A (supportIntervals p) b) ≤ entropy q ∧
      ∃ d, HasSum (fun x => relative (q x) (joint p x)) d ∧ -log (mass A p b) ≤ d ∧
      d ≤ entropy (joint p) - entropy q ∧
      entropy (joint p) - entropy q ≤ entropy (mapLaw (joint p) A.mulVec) +
        dimLoss (intervalDim A (supportIntervals p) b) ∧
      entropy (mapLaw (joint p) A.mulVec) ≤ SupportBox.budget A p := by
  obtain ⟨q,hq,box,off,m,cv,_,_,_,h⟩ :=
    Discrete.dimension hi (supportIntervalsBox _) (jointFirst p)
      (fun x e => jointSupport x e) (by rw [jointAvg]; exact hb)
  have ac : ∀ x, joint p x = 0 → q x = 0 := by
    intro x hx
    by_contra e
    exact (prod_pos (fun i _ => show 0 < (p i).p (x i) from box x e i)).ne' hx
  obtain ⟨d,dc,s⟩ := relativeEntropy hq ac cv
  obtain ⟨pos,lb⟩ := onFiberCost hq ac off s
  refine ⟨pos,q,hq,off,ac,m.trans (jointAvg p),cv,h,d,s,lb,dc,?_,projectedEntropy hb⟩
  unfold conditional at h
  linarith

end Mass
