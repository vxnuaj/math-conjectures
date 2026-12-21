/-
# Proofs.lean — Stage 4 valid historical lemmas

The declarations here formalize H01, H02, H03, H10, H11, H12, H15,
and the conditional repair implication H19.  None is promoted into the
live K3 dependency chain.
-/
import Msverify.Foundations

namespace Msverify.K3.Historical

namespace H01

variable {A : Type*} [Fintype A] [DecidableEq A]

def indicator (P : Finset A) (a : A) : ℝ :=
  if a ∈ P then 1 else 0

def potential (x y : A → ℝ) : ℝ :=
  ∑ a, (y a - x a) ^ 2

def movedLoad (y : A → ℝ) (d : ℝ) (P Q : Finset A) (a : A) : ℝ :=
  y a + d * (indicator Q a - indicator P a)

def localWeight (x y : A → ℝ) (d : ℝ) (P : Finset A) (a : A) : ℝ :=
  2 * (y a - x a) + d - 2 * d * indicator P a

def pathCost (w : A → ℝ) (P : Finset A) : ℝ :=
  ∑ a ∈ P, w a

omit [Fintype A] in
private theorem pointwise_move_weight
    (x y : A → ℝ) (d : ℝ) (P Q : Finset A) (a : A) :
    (movedLoad y d P Q a - x a) ^ 2 - (y a - x a) ^ 2 =
      d * (indicator Q a - indicator P a) *
        localWeight x y d P a := by
  classical
  by_cases hp : a ∈ P <;> by_cases hq : a ∈ Q <;>
    simp [movedLoad, indicator, localWeight, hp, hq] <;> ring

private theorem sum_indicator_mul (w : A → ℝ) (P : Finset A) :
    (∑ a, indicator P a * w a) = pathCost w P := by
  classical
  simp [indicator, pathCost]

private theorem sum_if_mem (S : Finset A) (f : A → ℝ) :
    (∑ a, if a ∈ S then f a else 0) = ∑ a ∈ S, f a := by
  classical
  simp

private theorem sum_disjoint_sdiff
    (P Q : Finset A) (f g : A → ℝ) :
    (∑ a,
      if a ∈ Q \ P then f a
      else if a ∈ P \ Q then -g a else 0) =
      (∑ a ∈ Q \ P, f a) - ∑ a ∈ P \ Q, g a := by
  classical
  calc
    (∑ a,
      if a ∈ Q \ P then f a
      else if a ∈ P \ Q then -g a else 0) =
        ∑ a,
          ((if a ∈ Q \ P then f a else 0) +
           if a ∈ P \ Q then -g a else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases hqp : a ∈ Q \ P
            · have hpq : a ∉ P \ Q := by
                intro h
                exact (Finset.mem_sdiff.mp hqp).2
                  (Finset.mem_sdiff.mp h).1
              simp [hqp, hpq]
            · simp [hqp]
    _ = (∑ a, if a ∈ Q \ P then f a else 0) +
        ∑ a, if a ∈ P \ Q then -g a else 0 := by
          rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ Q \ P, f a) +
        ∑ a ∈ P \ Q, -g a := by
          rw [sum_if_mem, sum_if_mem]
    _ = (∑ a ∈ Q \ P, f a) -
        ∑ a ∈ P \ Q, g a := by
          rw [Finset.sum_neg_distrib]
          ring

/-- **H01, weight form.**  The exact quadratic-potential change is the
demand times the alternative-path cost minus the current-path cost. -/
theorem quadratic_move_weight_formula
    (x y : A → ℝ) (d : ℝ) (P Q : Finset A) :
    potential x (movedLoad y d P Q) - potential x y =
      d * (pathCost (localWeight x y d P) Q -
        pathCost (localWeight x y d P) P) := by
  classical
  calc
    potential x (movedLoad y d P Q) - potential x y =
        ∑ a,
          ((movedLoad y d P Q a - x a) ^ 2 -
            (y a - x a) ^ 2) := by
          simp [potential, Finset.sum_sub_distrib]
    _ = ∑ a,
        d * (indicator Q a - indicator P a) *
          localWeight x y d P a := by
          apply Finset.sum_congr rfl
          intro a _
          exact pointwise_move_weight x y d P Q a
    _ = d * (pathCost (localWeight x y d P) Q -
        pathCost (localWeight x y d P) P) := by
          calc
            (∑ a, d * (indicator Q a - indicator P a) *
                localWeight x y d P a) =
                (∑ a, indicator Q a *
                    (d * localWeight x y d P a)) -
                  ∑ a, indicator P a *
                    (d * localWeight x y d P a) := by
                    rw [← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro a _
                    ring
            _ = pathCost (fun a => d * localWeight x y d P a) Q -
                pathCost (fun a => d * localWeight x y d P a) P := by
                  rw [sum_indicator_mul, sum_indicator_mul]
            _ = d * (pathCost (localWeight x y d P) Q -
                pathCost (localWeight x y d P) P) := by
                  unfold pathCost
                  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]

/-- **H01, displayed set-difference form.** -/
theorem quadratic_move_formula
    (x y : A → ℝ) (d : ℝ) (P Q : Finset A) :
    potential x (movedLoad y d P Q) - potential x y =
      (∑ a ∈ Q \ P, d * (d + 2 * (y a - x a))) -
      ∑ a ∈ P \ Q, d * (2 * (y a - x a) - d) := by
  classical
  calc
    potential x (movedLoad y d P Q) - potential x y =
        ∑ a,
          ((movedLoad y d P Q a - x a) ^ 2 -
            (y a - x a) ^ 2) := by
          simp [potential, Finset.sum_sub_distrib]
    _ = ∑ a,
        (if a ∈ Q \ P then d * (d + 2 * (y a - x a))
         else if a ∈ P \ Q then
           -(d * (2 * (y a - x a) - d))
         else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases hp : a ∈ P <;> by_cases hq : a ∈ Q <;>
            simp [movedLoad, indicator, hp, hq] <;> ring
    _ = (∑ a ∈ Q \ P, d * (d + 2 * (y a - x a))) -
        ∑ a ∈ P \ Q, d * (2 * (y a - x a) - d) := by
          exact sum_disjoint_sdiff P Q
            (fun a => d * (d + 2 * (y a - x a)))
            (fun a => d * (2 * (y a - x a) - d))

def WeakLocalMinimum
    (x y : A → ℝ) (d : ℝ) (P : Finset A)
    (alternatives : Finset (Finset A)) : Prop :=
  ∀ Q ∈ alternatives, potential x y ≤ potential x (movedLoad y d P Q)

def IsMinimumWeight
    (w : A → ℝ) (P : Finset A)
    (alternatives : Finset (Finset A)) : Prop :=
  ∀ Q ∈ alternatives, pathCost w P ≤ pathCost w Q

/-- **H01, equilibrium characterization.** -/
theorem weakLocalMinimum_iff_minimumWeight
    (x y : A → ℝ) (d : ℝ) (hd : 0 < d) (P : Finset A)
    (alternatives : Finset (Finset A)) :
    WeakLocalMinimum x y d P alternatives ↔
      IsMinimumWeight (localWeight x y d P) P alternatives := by
  constructor
  · intro h Q hQ
    have hp := h Q hQ
    rw [← sub_nonneg, quadratic_move_weight_formula] at hp
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hd).mp hp)
  · intro h Q hQ
    rw [← sub_nonneg, quadratic_move_weight_formula]
    exact mul_nonneg hd.le (sub_nonneg.mpr (h Q hQ))

end H01

namespace H02

variable {A I : Type*} [Fintype A] [Fintype I]

/-- **H02.**  Averaged path equilibrium implies the total
squared-deviation estimate.  `r` is the selected path indicator and `p`
is the normalized fractional path marginal. -/
theorem equilibrium_inequality
    (d : I → ℝ) (r p : I → A → ℝ) (δ : A → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hr : ∀ i a, r i a = 0 ∨ r i a = 1)
    (hp : ∀ i a, 0 ≤ p i a)
    (hδ : ∀ a, δ a = ∑ i, d i * (r i a - p i a))
    (heq : ∀ i,
      (∑ a, r i a *
        (2 * δ a + d i - 2 * d i * r i a)) ≤
      ∑ a, p i a *
        (2 * δ a + d i - 2 * d i * r i a)) :
    2 * ∑ a, (δ a) ^ 2 ≤
      ∑ i, (d i) ^ 2 *
        ((∑ a, r i a) + ∑ a, p i a) := by
  classical
  have hper : ∀ i,
      2 * d i * (∑ a, (r i a - p i a) * δ a) ≤
        (d i) ^ 2 * ((∑ a, r i a) + ∑ a, p i a) := by
    intro i
    let R : ℝ := ∑ a, r i a
    let P : ℝ := ∑ a, p i a
    let O : ℝ := ∑ a, p i a * r i a
    let T : ℝ := ∑ a, (r i a - p i a) * δ a
    have hfirst :
        (∑ a, 2 * (r i a - p i a) * δ a) = 2 * T := by
      dsimp [T]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hsecond :
        (∑ a, d i * (r i a + p i a - 2 * p i a * r i a)) =
          d i * (R + P - 2 * O) := by
      have htwice :
          (∑ a, 2 * p i a * r i a) =
            2 * ∑ a, p i a * r i a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hinside :
          (∑ a, (r i a + p i a - 2 * p i a * r i a)) =
            (∑ a, r i a) + (∑ a, p i a) -
              2 * (∑ a, p i a * r i a) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htwice]
      calc
        (∑ a, d i * (r i a + p i a - 2 * p i a * r i a)) =
            d i * ∑ a, (r i a + p i a - 2 * p i a * r i a) := by
              rw [Finset.mul_sum]
        _ = d i * (R + P - 2 * O) := by
              rw [hinside]
    have hexpand :
        (∑ a, r i a *
          (2 * δ a + d i - 2 * d i * r i a)) -
        (∑ a, p i a *
          (2 * δ a + d i - 2 * d i * r i a)) =
          2 * T - d i * (R + P - 2 * O) := by
      rw [← Finset.sum_sub_distrib]
      calc
        (∑ a,
          (r i a * (2 * δ a + d i - 2 * d i * r i a) -
           p i a * (2 * δ a + d i - 2 * d i * r i a))) =
            ∑ a,
              (2 * (r i a - p i a) * δ a -
                d i * (r i a + p i a - 2 * p i a * r i a)) := by
              apply Finset.sum_congr rfl
              intro a _
              rcases hr i a with hzero | hone
              · rw [hzero]
                ring
              · rw [hone]
                ring
        _ = 2 * T - d i * (R + P - 2 * O) := by
              rw [Finset.sum_sub_distrib, hfirst, hsecond]
    have hleft : 2 * T ≤ d i * (R + P - 2 * O) := by
      have h := sub_nonpos.mpr (heq i)
      rw [hexpand] at h
      linarith
    have hO : 0 ≤ O := by
      dsimp [O]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (hp i a) (by rcases hr i a with h | h <;> simp [h])
    have hcoarse : 2 * T ≤ d i * (R + P) := by
      have hdi := hd i
      nlinarith
    have hdi := hd i
    nlinarith
  have hleftIdentity :
      ∑ i, 2 * d i * (∑ a, (r i a - p i a) * δ a) =
        2 * ∑ a, (δ a) ^ 2 := by
    calc
      ∑ i, 2 * d i * (∑ a, (r i a - p i a) * δ a) =
          2 * ∑ i, ∑ a, d i * (r i a - p i a) * δ a := by
            simp only [Finset.mul_sum, mul_assoc]
      _ = 2 * ∑ a, ∑ i, d i * (r i a - p i a) * δ a := by
            rw [Finset.sum_comm]
      _ = 2 * ∑ a, (δ a) ^ 2 := by
            apply congrArg (fun z : ℝ => 2 * z)
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul, ← hδ a]
            ring
  calc
    2 * ∑ a, (δ a) ^ 2 =
        ∑ i, 2 * d i * (∑ a, (r i a - p i a) * δ a) :=
      hleftIdentity.symm
    _ ≤ ∑ i, (d i) ^ 2 *
        ((∑ a, r i a) + ∑ a, p i a) :=
      Finset.sum_le_sum fun i _ => hper i

variable {P : Type*} [Fintype P]

omit [Fintype I] in
/-- The averaging step used in H02, stated independently of graph
representation.  `alternative i p` is the arc indicator of path `p`,
`weight i` is the normalized path-decomposition distribution, and `r i`
is the selected path indicator. -/
theorem averaged_equilibrium_of_path_mixture
    (r : I → A → ℝ) (alternative : I → P → A → ℝ)
    (weight : I → P → ℝ) (p : I → A → ℝ)
    (cost : I → A → ℝ)
    (hweight : ∀ i q, 0 ≤ weight i q)
    (hweight_sum : ∀ i, ∑ q, weight i q = 1)
    (hreconstruct : ∀ i a,
      p i a = ∑ q, weight i q * alternative i q a)
    (hminimum : ∀ i q,
      (∑ a, r i a * cost i a) ≤
        ∑ a, alternative i q a * cost i a) :
    ∀ i,
      (∑ a, r i a * cost i a) ≤
        ∑ a, p i a * cost i a := by
  classical
  intro i
  let selectedCost : ℝ := ∑ a, r i a * cost i a
  have havg :
      (∑ q, weight i q * selectedCost) ≤
        ∑ q, weight i q *
          (∑ a, alternative i q a * cost i a) :=
    Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hminimum i q) (hweight i q)
  have hleft :
      (∑ q, weight i q * selectedCost) = selectedCost := by
    rw [← Finset.sum_mul, hweight_sum]
    simp
  have hright :
      (∑ q, weight i q *
        (∑ a, alternative i q a * cost i a)) =
          ∑ a, p i a * cost i a := by
    calc
      (∑ q, weight i q *
        (∑ a, alternative i q a * cost i a)) =
          ∑ q, ∑ a,
            weight i q * alternative i q a * cost i a := by
              apply Finset.sum_congr rfl
              intro q _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              ring
      _ = ∑ a, ∑ q,
          weight i q * alternative i q a * cost i a := by
            rw [Finset.sum_comm]
      _ = ∑ a, p i a * cost i a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hreconstruct]
            rw [Finset.sum_mul]
  simpa [selectedCost, hleft, hright] using havg

/-- **H02, full finite-mixture form.**  Minimum path cost is averaged
against an explicit normalized path decomposition, then the exact
equilibrium inequality follows. -/
theorem equilibrium_inequality_from_path_mixture
    (d : I → ℝ) (r : I → A → ℝ)
    (alternative : I → P → A → ℝ)
    (weight : I → P → ℝ) (p : I → A → ℝ) (δ : A → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hr : ∀ i a, r i a = 0 ∨ r i a = 1)
    (hp : ∀ i a, 0 ≤ p i a)
    (hδ : ∀ a, δ a = ∑ i, d i * (r i a - p i a))
    (hweight : ∀ i q, 0 ≤ weight i q)
    (hweight_sum : ∀ i, ∑ q, weight i q = 1)
    (hreconstruct : ∀ i a,
      p i a = ∑ q, weight i q * alternative i q a)
    (hminimum : ∀ i q,
      (∑ a, r i a *
        (2 * δ a + d i - 2 * d i * r i a)) ≤
      ∑ a, alternative i q a *
        (2 * δ a + d i - 2 * d i * r i a)) :
    2 * ∑ a, (δ a) ^ 2 ≤
      ∑ i, (d i) ^ 2 *
        ((∑ a, r i a) + ∑ a, p i a) := by
  apply equilibrium_inequality d r p δ hd hr hp hδ
  exact averaged_equilibrium_of_path_mixture
    r alternative weight p
    (fun i a => 2 * δ a + d i - 2 * d i * r i a)
    hweight hweight_sum hreconstruct hminimum

end H02

namespace H03

open Set
open Filter

variable {A R : Type*} [Fintype A] [Fintype R] [Nonempty R]

def sqPotential (load : R → A → ℝ) (x : A → ℝ) (r : R) : ℝ :=
  ∑ a, (load r a - x a) ^ 2

def GenericPotential (load : R → A → ℝ) (x : A → ℝ) : Prop :=
  ∀ r r', load r ≠ load r' →
    sqPotential load x r ≠ sqPotential load x r'

def StrictLocalMinimum
    (load : R → A → ℝ) (adjacent : R → R → Prop)
    (x : A → ℝ) (r : R) : Prop :=
  ∀ r', adjacent r r' → load r' ≠ load r →
    sqPotential load x r < sqPotential load x r'

def FinalGoodAt
    (load : R → A → ℝ) (budget : ℝ) (x : A → ℝ) (r : R) : Prop :=
  ∀ a, |load r a - x a| ≤ budget

theorem exists_strictLocalMinimum_of_generic
    (load : R → A → ℝ) (adjacent : R → R → Prop)
    (x : A → ℝ) (hx : GenericPotential load x) :
    ∃ r, StrictLocalMinimum load adjacent x r := by
  classical
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_min_image (Finset.univ : Finset R)
      (sqPotential load x) Finset.univ_nonempty
  refine ⟨r, ?_⟩
  intro r' _ hload
  have hle := hr r' (Finset.mem_univ r')
  have hne : sqPotential load x r ≠ sqPotential load x r' :=
    hx r r' (Ne.symm hload)
  exact lt_of_le_of_ne hle hne

omit [Fintype A] [Fintype R] [Nonempty R] in
theorem finalGoodAt_isClosed
    (load : R → A → ℝ) (budget : ℝ) (r : R) :
    IsClosed {x : A → ℝ | FinalGoodAt load budget x r} := by
  classical
  rw [show {x : A → ℝ | FinalGoodAt load budget x r} =
      ⋂ a, {x : A → ℝ | |load r a - x a| ≤ budget} by
        ext x
        simp [FinalGoodAt]]
  apply isClosed_iInter
  intro a
  exact isClosed_le
    ((continuous_const.sub (continuous_apply a)).abs)
    continuous_const

omit [Fintype R] [Nonempty R] in
theorem continuous_sqPotential
    (load : R → A → ℝ) (r : R) :
    Continuous (fun x : A → ℝ => sqPotential load x r) := by
  unfold sqPotential
  fun_prop

def relevantPairs (load : R → A → ℝ) : Set (R × R) :=
  {p | load p.1 ≠ load p.2}

def pairGood (load : R → A → ℝ) (p : R × R) : Set (A → ℝ) :=
  {x | sqPotential load x p.1 ≠ sqPotential load x p.2}

omit [Fintype R] [Nonempty R] in
lemma potential_difference_line
    (load : R → A → ℝ) (x u : A → ℝ) (r r' : R) (t : ℝ) :
    sqPotential load (x + t • (u - x)) r -
        sqPotential load (x + t • (u - x)) r' =
      (1 - t) * (sqPotential load x r - sqPotential load x r') +
        t * (sqPotential load u r - sqPotential load u r') := by
  classical
  unfold sqPotential
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  calc
    ∑ a,
        ((load r a - (x + t • (u - x)) a) ^ 2 -
          (load r' a - (x + t • (u - x)) a) ^ 2) =
        ∑ a,
          ((1 - t) * ((load r a - x a) ^ 2 -
            (load r' a - x a) ^ 2) +
          t * ((load r a - u a) ^ 2 -
            (load r' a - u a) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    _ = (1 - t) *
          ∑ a, ((load r a - x a) ^ 2 -
            (load r' a - x a) ^ 2) +
        t * ∑ a, ((load r a - u a) ^ 2 -
            (load r' a - u a) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

omit [Fintype R] [Nonempty R] in
/-- A single potential-tie hyperplane has relatively dense complement
inside any convex feasible set containing all routing loads. -/
theorem pair_potential_neq_relatively_dense
    (load : R → A → ℝ) (feasible : Set (A → ℝ))
    (hconvex : Convex ℝ feasible)
    (hload : ∀ r, load r ∈ feasible)
    (r r' : R) (hneq : load r ≠ load r') :
    feasible ⊆ closure (feasible ∩ pairGood load (r, r')) := by
  classical
  intro x hx
  by_cases hxgood :
      sqPotential load x r ≠ sqPotential load x r'
  · exact subset_closure ⟨hx, hxgood⟩
  · rw [mem_closure_iff_seq_limit]
    let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let y : ℕ → (A → ℝ) :=
      fun n => x + τ n • (load r - x)
    refine ⟨y, ?_, ?_⟩
    · intro n
      have hτpos : 0 < τ n := by
        dsimp [τ]
        positivity
      have hτle : τ n ≤ 1 := by
        dsimp [τ]
        apply (div_le_one (by positivity)).2
        norm_num
      have hyfeasible : y n ∈ feasible := by
        dsimp [y]
        exact hconvex.add_smul_sub_mem hx (hload r) ⟨hτpos.le, hτle⟩
      refine ⟨hyfeasible, ?_⟩
      change sqPotential load (y n) r ≠ sqPotential load (y n) r'
      have hxzero :
          sqPotential load x r - sqPotential load x r' = 0 :=
        sub_eq_zero.mpr (not_ne_iff.mp hxgood)
      have hcoord : ∃ a, load r a ≠ load r' a := by
        by_contra h
        push Not at h
        exact hneq (funext h)
      obtain ⟨a, ha⟩ := hcoord
      have hsumpos :
          0 < ∑ z, (load r' z - load r z) ^ 2 := by
        apply (Finset.sum_pos_iff_of_nonneg
          (fun z _ => sq_nonneg (load r' z - load r z))).2
        exact ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero
          (sub_ne_zero.mpr ha.symm)⟩
      have hu :
          sqPotential load (load r) r -
              sqPotential load (load r) r' =
            -∑ z, (load r' z - load r z) ^ 2 := by
        unfold sqPotential
        simp only [sub_self, pow_two, zero_mul,
          Finset.sum_const_zero, zero_sub]
      intro heq
      have hdiff :
          sqPotential load (y n) r -
              sqPotential load (y n) r' = 0 :=
        sub_eq_zero.mpr heq
      rw [show y n = x + τ n • (load r - x) by rfl,
          potential_difference_line, hxzero, hu] at hdiff
      nlinarith
    · have hτ :
          Tendsto τ atTop (nhds 0) := by
        simpa [τ] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1))
              atTop (nhds 0))
      have hscaled :
          Tendsto (fun n => τ n • (load r - x))
            atTop (nhds 0) :=
        by simpa using hτ.smul_const (load r - x)
      simpa [y] using (tendsto_const_nhds.add hscaled)

def subtypePairGood
    (load : R → A → ℝ) (feasible : Set (A → ℝ))
    (p : R × R) : Set feasible :=
  {x | sqPotential load x.1 p.1 ≠ sqPotential load x.1 p.2}

omit [Fintype R] [Nonempty R] in
theorem subtypePairGood_dense
    (load : R → A → ℝ) (feasible : Set (A → ℝ))
    (hconvex : Convex ℝ feasible)
    (hload : ∀ r, load r ∈ feasible)
    (p : R × R) (hp : load p.1 ≠ load p.2) :
    Dense (subtypePairGood load feasible p) := by
  rw [Subtype.dense_iff]
  have himage :
      ((fun z : feasible => (z : A → ℝ)) ''
          subtypePairGood load feasible p) =
        feasible ∩ pairGood load p := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hgood⟩
      exact ⟨⟨x, hx⟩, hgood, rfl⟩
  rw [himage]
  exact pair_potential_neq_relatively_dense
    load feasible hconvex hload p.1 p.2 hp

omit [Fintype R] [Nonempty R] in
theorem subtypePairGood_isOpen
    (load : R → A → ℝ) (feasible : Set (A → ℝ))
    (p : R × R) :
    IsOpen (subtypePairGood load feasible p) := by
  have h1 : Continuous (fun x : feasible =>
      sqPotential load x.1 p.1) :=
    (continuous_sqPotential load p.1).comp continuous_subtype_val
  have h2 : Continuous (fun x : feasible =>
      sqPotential load x.1 p.2) :=
    (continuous_sqPotential load p.2).comp continuous_subtype_val
  exact isOpen_ne_fun h1 h2

omit [Nonempty R] in
/-- Generic aggregate vectors are relatively dense in a convex feasible
set containing every routing load.  This formalizes the affine-avoidance
step that had previously remained only in the paper proof. -/
theorem genericPotential_relatively_dense
    (load : R → A → ℝ) (feasible : Set (A → ℝ))
    (hconvex : Convex ℝ feasible)
    (hload : ∀ r, load r ∈ feasible) :
    feasible ⊆ closure
      (feasible ∩ {x : A → ℝ | GenericPotential load x}) := by
  classical
  let pairs := relevantPairs load
  let goods : Set (Set feasible) :=
    subtypePairGood load feasible '' pairs
  have hpairs : pairs.Finite := Set.toFinite pairs
  have hgoods : goods.Finite :=
    hpairs.image (subtypePairGood load feasible)
  have hopen : ∀ t ∈ goods, IsOpen t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := ht
    exact subtypePairGood_isOpen load feasible p
  have hdense : ∀ t ∈ goods, Dense t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := ht
    exact subtypePairGood_dense load feasible hconvex hload p hp
  have hset :
      {x : feasible | GenericPotential load x.1} = ⋂₀ goods := by
    ext x
    change GenericPotential load x.1 ↔ x ∈ ⋂₀ goods
    constructor
    · intro hx
      rw [mem_sInter]
      intro t ht
      obtain ⟨p, hp, rfl⟩ := ht
      exact hx p.1 p.2 hp
    · intro hx r r' hr
      rw [mem_sInter] at hx
      exact hx (subtypePairGood load feasible (r, r'))
        ⟨(r, r'), hr, rfl⟩
  have hsubdense :
      Dense {x : feasible | GenericPotential load x.1} := by
    rw [hset]
    exact hgoods.dense_sInter hopen hdense
  rw [Subtype.dense_iff] at hsubdense
  have himage :
      ((fun z : feasible => (z : A → ℝ)) ''
          {x : feasible | GenericPotential load x.1}) =
        feasible ∩ {x : A → ℝ | GenericPotential load x} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hgeneric⟩
      exact ⟨⟨x, hx⟩, hgeneric, rfl⟩
  rwa [himage] at hsubdense

omit [Nonempty R] in
/-- A finite union of closed good-routing regions that contains a dense
set contains the entire reference space. -/
theorem finite_closed_cover_of_dense
    {X : Type*} [TopologicalSpace X]
    (good : R → Set X) (hclosed : ∀ r, IsClosed (good r))
    (denseSet : Set X) (hdense : Dense denseSet)
    (hcover : denseSet ⊆ ⋃ r, good r) :
    ∀ x, ∃ r, x ∈ good r := by
  classical
  let U : Set X := ⋃ r, good r
  have hUclosed : IsClosed U :=
    isClosed_iUnion_of_finite hclosed
  have hclosure : closure denseSet ⊆ U := by
    rw [← hUclosed.closure_eq]
    exact closure_mono hcover
  intro x
  have hx : x ∈ U := by
    apply hclosure
    rw [hdense.closure_eq]
    exact Set.mem_univ x
  simpa [U] using hx

omit [Nonempty R] in
/-- Relative version of the finite closed-cover argument.  This is the
form needed for the feasible aggregate polytope: generic points need only
be dense *inside* the feasible set. -/
theorem finite_closed_cover_of_relatively_dense
    {X : Type*} [TopologicalSpace X]
    (good : R → Set X) (hclosed : ∀ r, IsClosed (good r))
    (feasible denseSet : Set X)
    (hdense : feasible ⊆ closure (feasible ∩ denseSet))
    (hcover : feasible ∩ denseSet ⊆ ⋃ r, good r) :
    ∀ x ∈ feasible, ∃ r, x ∈ good r := by
  classical
  let U : Set X := ⋃ r, good r
  have hUclosed : IsClosed U :=
    isClosed_iUnion_of_finite hclosed
  have hclosure : closure (feasible ∩ denseSet) ⊆ U := by
    rw [← hUclosed.closure_eq]
    exact closure_mono hcover
  intro x hx
  have hxU : x ∈ U :=
    hclosure (hdense hx)
  simpa [U] using hxU

/-- **H03.**  Exact finite strict-local-minimum reduction.  This ambient-space
variant is included for comparison. Use the relative theorem below for flows. -/
theorem strict_local_minimum_reduction
    (load : R → A → ℝ) (adjacent : R → R → Prop) (budget : ℝ)
    (hdense : Dense {x : A → ℝ | GenericPotential load x})
    (hstrict : ∀ x r,
      GenericPotential load x →
      StrictLocalMinimum load adjacent x r →
      FinalGoodAt load budget x r) :
    ∀ x, ∃ r, FinalGoodAt load budget x r := by
  apply finite_closed_cover_of_dense
    (R := R)
    (good := fun r => {x | FinalGoodAt load budget x r})
    (denseSet := {x | GenericPotential load x})
  · exact fun r => finalGoodAt_isClosed load budget r
  · exact hdense
  · intro x hx
    obtain ⟨r, hr⟩ :=
      exists_strictLocalMinimum_of_generic load adjacent x hx
    exact Set.mem_iUnion.mpr ⟨r, hstrict x r hx hr⟩

/-- **H03, exact feasible-set form.**  If generic feasible aggregates
are relatively dense and every strict local minimum at such an aggregate
is final-good, every feasible aggregate has a final-good routing. -/
theorem strict_local_minimum_reduction_on
    (load : R → A → ℝ) (adjacent : R → R → Prop) (budget : ℝ)
    (feasible : Set (A → ℝ))
    (hdense :
      feasible ⊆ closure
        (feasible ∩ {x : A → ℝ | GenericPotential load x}))
    (hstrict : ∀ x ∈ feasible, ∀ r,
      GenericPotential load x →
      StrictLocalMinimum load adjacent x r →
      FinalGoodAt load budget x r) :
    ∀ x ∈ feasible, ∃ r, FinalGoodAt load budget x r := by
  apply finite_closed_cover_of_relatively_dense
    (R := R)
    (good := fun r => {x | FinalGoodAt load budget x r})
    (feasible := feasible)
    (denseSet := {x | GenericPotential load x})
  · exact fun r => finalGoodAt_isClosed load budget r
  · exact hdense
  · intro x hx
    obtain ⟨r, hr⟩ :=
      exists_strictLocalMinimum_of_generic load adjacent x hx.2
    exact Set.mem_iUnion.mpr ⟨r, hstrict x hx.1 r hx.2 hr⟩

/-- **H03, full feasible-set form.**  Convexity and inclusion of every
routing load imply the required relative generic density, so density is
not left as an extra theorem hypothesis. -/
theorem strict_local_minimum_reduction_on_convex
    (load : R → A → ℝ) (adjacent : R → R → Prop) (budget : ℝ)
    (feasible : Set (A → ℝ))
    (hconvex : Convex ℝ feasible)
    (hload : ∀ r, load r ∈ feasible)
    (hstrict : ∀ x ∈ feasible, ∀ r,
      GenericPotential load x →
      StrictLocalMinimum load adjacent x r →
      FinalGoodAt load budget x r) :
    ∀ x ∈ feasible, ∃ r, FinalGoodAt load budget x r := by
  apply strict_local_minimum_reduction_on
    load adjacent budget feasible
  · exact genericPotential_relatively_dense
      load feasible hconvex hload
  · exact hstrict

end H03

namespace H10

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
/-- **H10 / P1.**  A barycenter bounds the weight of members carrying a
fixed positive threshold. -/
theorem pinch_bound_p1
    (weight load : R → ℝ) (W : Finset R)
    (x' threshold : ℝ)
    (hweight : ∀ r, 0 ≤ weight r)
    (hload : ∀ r, 0 ≤ load r)
    (hbary : x' = ∑ r, weight r * load r)
    (hcarry : ∀ r ∈ W, threshold ≤ load r)
    (hthreshold : 0 < threshold) :
    (∑ r ∈ W, weight r) ≤ x' / threshold := by
  have hW :
      threshold * (∑ r ∈ W, weight r) ≤
        ∑ r ∈ W, weight r * load r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr =>
      (by simpa [mul_comm] using
        mul_le_mul_of_nonneg_left (hcarry r hr) (hweight r))
  have hsub :
      (∑ r ∈ W, weight r * load r) ≤
        ∑ r, weight r * load r := by
    exact Finset.sum_le_univ_sum_of_nonneg fun r =>
      mul_nonneg (hweight r) (hload r)
  rw [← hbary] at hsub
  apply (le_div_iff₀ hthreshold).2
  linarith

end H10

namespace H11

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
/-- **H11 / P2.**  Exact fixed-arc damaged-mixture cap. -/
theorem pinch_bound_p2
    (weight load : R → ℝ) (W : Finset R)
    (x' e1 w : ℝ)
    (hweight : ∀ r, 0 ≤ weight r)
    (hload : ∀ r, 0 ≤ load r)
    (hbary : x' = ∑ r, weight r * load r)
    (hx : 0 ≤ x') (hw : w < e1)
    (hdamaged : ∀ r ∈ W, x' + e1 - w ≤ load r) :
    (∑ r ∈ W, weight r) ≤ x' / (x' + e1 - w) ∧
      x' / (x' + e1 - w) < 1 := by
  have hT : 0 < x' + e1 - w := by linarith
  have hW :
      (x' + e1 - w) * (∑ r ∈ W, weight r) ≤
        ∑ r ∈ W, weight r * load r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr =>
      (by simpa [mul_comm] using
        mul_le_mul_of_nonneg_left (hdamaged r hr) (hweight r))
  have hsub :
      (∑ r ∈ W, weight r * load r) ≤
        ∑ r, weight r * load r := by
    exact Finset.sum_le_univ_sum_of_nonneg fun r =>
      mul_nonneg (hweight r) (hload r)
  rw [← hbary] at hsub
  constructor
  · apply (le_div_iff₀ hT).2
    linarith
  · exact (div_lt_one hT).2 (by linarith)

end H11

namespace H12

variable {R I : Type*} [Fintype R] [Fintype I]

/-- **H12 / Q.**  Mixture marginals preserve only the weighted aggregate
identity. -/
theorem mixture_marginal_identity
    (weight : R → ℝ) (presence : R → I → ℝ)
    (e p : I → ℝ)
    (hbary :
      (∑ r, weight r * ∑ i, e i * presence r i) =
        ∑ i, e i * p i) :
    (∑ i, e i * ∑ r, weight r * presence r i) =
      ∑ i, e i * p i := by
  calc
    (∑ i, e i * ∑ r, weight r * presence r i) =
        ∑ i, ∑ r, weight r * (e i * presence r i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
    _ = ∑ r, ∑ i, weight r * (e i * presence r i) := by
          rw [Finset.sum_comm]
    _ = ∑ r, weight r * ∑ i, e i * presence r i := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
    _ = ∑ i, e i * p i := hbary

/-- Aggregate equality does not imply coordinatewise equality. -/
theorem aggregate_not_commoditywise :
    let q : Fin 2 → ℝ := ![1, 0]
    let p : Fin 2 → ℝ := ![0, 1]
    let e : Fin 2 → ℝ := ![1, 1]
    (∑ i, e i * q i) = ∑ i, e i * p i ∧ q ≠ p := by
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]

omit [Fintype V] in
/-- A path marginal of a probability mixture is itself a feasible unit
source-terminal flow.  This is the flow-feasibility clause of Q, separate
from its weighted aggregate identity. -/
theorem path_marginal_is_unit_flow
    (tail head : A → V) (s t : V)
    (weight : R → ℝ)
    (path : R → DirectedPath tail head s t)
    (hweight : ∀ r, 0 ≤ weight r)
    (hweight_sum : ∑ r, weight r = 1) :
    RealSTFlow tail head s t 1
      (fun a => ∑ r, weight r * ((path r).flow a : ℝ)) := by
  constructor
  · intro a
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (hweight r)
        (by exact_mod_cast (path r).flow_nonneg a)
  · intro v
    rw [div_fintype_sum]
    calc
      (∑ r,
        div tail head
          (fun a => weight r * ((path r).flow a : ℝ)) v) =
          ∑ r, weight r * realEndpointBalance s t 1 v := by
            apply Finset.sum_congr rfl
            intro r _
            rw [(path r).real_div_smul]
            simpa using
              (realEndpointBalance_mul s t (weight r) 1 v).symm
      _ = realEndpointBalance s t 1 v := by
            rw [← Finset.sum_mul, hweight_sum]
            simp

omit [Fintype V] in
/-- **H12, full graph/path-mixture form.**  An explicit probability
mixture of actual routings produces feasible unit-flow marginals for
every commodity, while its rounded-load barycenter determines only the
weighted aggregate of those marginals. -/
theorem full_mixture_marginal_identity
    (tail head : A → V) (s : V) (terminal : I → V)
    (weight : R → ℝ)
    (path : R → ∀ i, DirectedPath tail head s (terminal i))
    (e : I → ℝ) (p : I → A → ℝ)
    (hweight : ∀ r, 0 ≤ weight r)
    (hweight_sum : ∑ r, weight r = 1)
    (hbary : ∀ a,
      (∑ r, weight r *
        ∑ i, e i * ((path r i).flow a : ℝ)) =
      ∑ i, e i * p i a) :
    (∀ i,
      RealSTFlow tail head s (terminal i) 1
        (fun a => ∑ r,
          weight r * ((path r i).flow a : ℝ))) ∧
    ∀ a,
      (∑ i, e i * ∑ r,
        weight r * ((path r i).flow a : ℝ)) =
      ∑ i, e i * p i a := by
  constructor
  · intro i
    exact path_marginal_is_unit_flow tail head s (terminal i)
      weight (fun r => path r i) hweight hweight_sum
  · intro a
    exact mixture_marginal_identity weight
      (fun r i => ((path r i).flow a : ℝ)) e (fun i => p i a)
      (hbary a)

end H12

namespace H15

/-- **H15, down switch.** -/
theorem stageA_down_upper_safe
    (D e1 e3 w : ℝ)
    (hD : D ≤ e1 - e3) (hw : w < e3) :
    D < e1 - w := by
  linarith

/-- **H15, up switch.** -/
theorem stageA_up_lower_safe
    (D e1 e3 ell : ℝ)
    (hD : -(e1 - e3) ≤ D) (hell : ell < e3) :
    -(e1 - ell) < D := by
  linarith

end H15

namespace H19

variable {Cut Arc : Type*} [Fintype Cut] [Fintype Arc]
variable [DecidableEq Cut] [DecidableEq Arc]

def deficit
    (base : Cut → ℤ) (eligible : Cut → Finset Arc)
    (raised : Finset Arc) (c : Cut) : ℤ :=
  base c - ((eligible c ∩ raised).card : ℤ)

omit [Fintype Cut] [Fintype Arc] [DecidableEq Cut] in
/-- Raising an eligible, previously unraised arc lowers that cut's
deficit by exactly one. -/
theorem deficit_insert
    (base : Cut → ℤ) (eligible : Cut → Finset Arc)
    (raised : Finset Arc) (c : Cut) (a : Arc)
    (ha : a ∈ eligible c) (har : a ∉ raised) :
    deficit base eligible (insert a raised) c =
      deficit base eligible raised c - 1 := by
  simp [deficit, ha, har]
  omega

omit [Fintype Cut] [DecidableEq Cut] in
/-- **H19 / conditional P2 conclusion.**  If every initially positive
cut deficit is at most its number of eligible exits, raising all eligible
exits closes every deficit.  The one-at-a-time version follows from
`deficit_insert` and uses no additional Hall condition. -/
theorem raise_all_repairs_closes_deficits
    (base : Cut → ℤ) (eligible : Cut → Finset Arc)
    (hcount : ∀ c, 0 < base c →
      base c ≤ (eligible c).card) :
    ∀ c, deficit base eligible Finset.univ c ≤ 0 := by
  intro c
  rw [deficit]
  simp only [Finset.inter_univ]
  by_cases hpos : 0 < base c
  · have h := hcount c hpos
    exact sub_nonpos.mpr (by exact_mod_cast h)
  · omega

end H19

end Msverify.K3.Historical
