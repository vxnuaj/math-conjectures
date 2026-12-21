import MixedSites
noncomputable section
open Finset Real Matrix
namespace Mass.Discrete
variable {α β : Type} {p : α → ℝ}

theorem Prob.pull (hp : Prob p) (f : α → β) (g : β → ℝ) {v : ℝ}
    (h : HasSum (fun y => g y * mapLaw p f y) v) :
    HasSum (fun x => g (f x) * p x) v := by
  have parts (x : α) : ∃! y, x ∈ f ⁻¹' ({y} : Set β) :=
    ⟨f x,rfl,fun y (e : f x = y) => e.symm⟩
  have e : Summable (fun x => |g (f x)| * p x) := by
    refine (summable_partition (fun x => mul_nonneg (abs_nonneg (g (f x))) (hp.nn x))
      parts).mpr ⟨?_,?_⟩
    · intro y
      exact ((hp.norm.summable.subtype (f ⁻¹' {y})).mul_left |g y|).congr
        (fun x => by rw [show f x = y from x.property]; rfl)
    simpa only [hp.change f (fun y => |g y|),abs_mul,abs_of_nonneg ((hp.project f).nn _)]
      using h.summable.abs
  have sm : Summable (fun x => g (f x) * p x) := by
    apply Summable.of_abs
    simpa only [abs_mul,abs_of_nonneg (hp.nn _)] using e
  rw [← (hp.projectSum f g sm.hasSum).unique h]
  exact sm.hasSum

variable {n : ℕ}

theorem jointMarginal (p : Fin n → Law) (i : Fin n) :
    mapLaw (joint p) (fun x => x i) = (p i).p := by
  funext t
  rw [mapLaw,_root_.tsum_subtype]
  convert (Counting.marginalAtom p i t).tsum_eq using 1
  apply tsum_congr
  intro x
  by_cases e : x i = t <;> simp [Set.indicator,e]

theorem jointSum (p : Fin n → Law) (i : Fin n) (G : ℤ → ℝ) {v : ℝ}
    (h : HasSum (fun t => G t * (p i).p t) v) :
    HasSum (fun x => G (x i) * joint p x) v := by
  have hp : Prob (joint p) := ⟨nn _,normalized _⟩
  exact hp.pull (fun x => x i) G (by rw [jointMarginal]; exact h)

theorem jointMean (p : Fin n → Law) (i : Fin n) :
    HasSum (fun x => (x i:ℝ) * joint p x) ((p i).mean) :=
  jointSum p i (fun t => (t:ℝ)) (integrability (p i)).1.hasSum

theorem jointFirst (p : Fin n → Law) : First (joint p) :=
  ⟨⟨nn p,normalized p⟩,fun i => (jointMean p i).summable⟩

theorem jointAvg (p : Fin n → Law) : avg (joint p) = means p :=
  funext fun i => (jointMean p i).tsum_eq

theorem entropyProduct (p : Fin n → Law) (hs : ∀ i, Summable (fun x => negMulLog ((p i).p x))) :
    entropy (joint p) = ∑ i, entropy (p i).p := by
  have e (i) : HasSum (fun x => -log ((p i).p (x i)) * joint p x) (entropy (p i).p) := by
    apply jointSum p i (fun t => -log ((p i).p t))
    apply (hs i).hasSum.congr_fun
    intro x
    rw [negMulLog,neg_mul,neg_mul,mul_comm]
  apply (jointFirst p).entSum.unique
  refine (hasSum_sum (fun i _ => e i)).congr_fun ?_
  intro x
  rw [← sum_mul,negMulLog]
  by_cases z : joint p x = 0
  · simp [z]
  have nz (i) (_ : i ∈ univ) : (p i).p (x i) ≠ 0 :=
    fun h => z (prod_eq_zero (mem_univ _) h)
  rw [joint,log_prod nz,sum_neg_distrib]
  ring
end Mass.Discrete
