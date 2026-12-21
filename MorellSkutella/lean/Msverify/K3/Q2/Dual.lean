/- Exact real feasibility alternatives for the Q2 lower, thin, and mid rows. -/
import Msverify.Foundations.Alternative
import Msverify.K3.Q2.Endpoint
import Msverify.K3.Q2.JointFractional

namespace Msverify.K3.Q2.Dual
open EstablishedBounds

noncomputable section

variable {V A : Type*}

abbrev Rows (V A : Type*) := V ⊕ V ⊕ A ⊕ A ⊕ A
abbrev Cols (A : Type*) := Rows A A

def pack (f g : V → ℝ) (h i j : A → ℝ) : Rows V A → ℝ :=
  Sum.elim f (Sum.elim g (Sum.elim h (Sum.elim i j)))

theorem unpack (z : Rows V A → ℝ) :
    ∃ f g h i j, z = pack (V := V) (A := A) f g h i j := by
  refine ⟨fun r => z (.inl r),fun r => z (.inr (.inl r)),
    fun a => z (.inr (.inr (.inl a))),fun a => z (.inr (.inr (.inr (.inl a)))),
    fun a => z (.inr (.inr (.inr (.inr a)))),?_⟩
  funext k
  rcases k with x|x|x|x|x <;> rfl

def flag (T : A → Prop) (a : A) : ℝ := by
  classical
  exact if T a then 1 else 0

theorem flag_of {T : A → Prop} {a : A} (h : T a) : flag T a = 1 := by simp [flag,h]
theorem flag_out {T : A → Prop} {a : A} (h : ¬ T a) : flag T a = 0 := by simp [flag,h]
theorem flag_nn (T : A → Prop) (a : A) : 0 ≤ flag T a := by unfold flag; split <;> norm_num

variable (tail head : A → V) (T M : A → Prop) (L : A → ℤ)
  (φ ψ : V → ℝ) (μ τ β : A → ℝ)
  [DecidableEq V] [DecidableEq A]

def inc (a : A) (v : V) : ℝ :=
  (if tail a = v then 1 else 0) - if head a = v then 1 else 0

def single (a : A) (q : ℝ) (e : A) : ℝ := if a = e then q else 0

def col : Cols A → Rows V A → ℝ
  | .inl a => pack (inc tail head a) 0 (single a (-1)) (single a (flag T a)) (single a (flag M a))
  | .inr (.inl a) => pack 0 (inc tail head a) (single a (-1)) (single a (flag T a)) 0
  | .inr (.inr (.inl a)) => pack 0 0 (single a 1) 0 0
  | .inr (.inr (.inr (.inl a))) => pack 0 0 0 (single a 1) 0
  | .inr (.inr (.inr (.inr a))) => pack 0 0 0 0 (single a 1)

def rhs (B R : V → ℝ) : Rows V A → ℝ :=
  pack B R (fun a => -(L a : ℝ)) (flag T) (flag M)

def blueCost (a : A) : ℝ :=
  φ (tail a) - φ (head a) - μ a + flag T a * τ a + flag M a * β a

def redCost (a : A) : ℝ :=
  ψ (tail a) - ψ (head a) - μ a + flag T a * τ a

structure Admissible : Prop where
  lower : ∀ a, 0 ≤ μ a
  thin : ∀ a, 0 ≤ τ a
  mid : ∀ a, 0 ≤ β a
  blue : ∀ a, 0 ≤ blueCost tail head T M φ μ τ β a
  red : ∀ a, 0 ≤ redCost tail head T ψ μ τ a

variable [Fintype V] [Fintype A]

def value (B R : V → ℝ) : ℝ :=
  (∑ v, φ v * B v) + (∑ v, ψ v * R v) +
  ∑ a, (flag T a * τ a + flag M a * β a - μ a * L a)

omit [DecidableEq V] [DecidableEq A] in
theorem pair (f g : V → ℝ) (h i j : A → ℝ) :
    cost (pack φ ψ μ τ β) (pack f g h i j) =
      cost φ f + (cost ψ g + (cost μ h + (cost τ i + cost β j))) := by
  simp [cost,pack,Fintype.sum_sum_type]

omit [DecidableEq A] [Fintype A] in
theorem cost_inc (a : A) :
    cost φ (inc tail head a) = φ (tail a) - φ (head a) := by
  simp [cost,inc,mul_sub,Finset.sum_sub_distrib,mul_ite]

omit [DecidableEq V] [Fintype V] in
theorem cost_single (a : A) (q : ℝ) : cost μ (single a q) = μ a * q := by
  simp [cost,single,mul_ite]

theorem cost_zero {X : Type*} [Fintype X] (f : X → ℝ) : cost f 0 = 0 := by simp [cost]

theorem pair_col :
    (fun j => cost (pack φ ψ μ τ β) (col tail head T M j)) =
      pack (blueCost tail head T M φ μ τ β) (redCost tail head T ψ μ τ) μ τ β := by
  funext j
  rcases j with a|a|a|a|a <;>
    simp only [col,pair,cost_inc,cost_zero,cost_single] <;>
    simp [pack,blueCost,redCost] <;> ring

omit [DecidableEq V] [DecidableEq A] in
theorem pair_rhs (B R : V → ℝ) :
    cost (pack φ ψ μ τ β) (rhs T M L B R) = value T M L φ ψ μ τ β B R := by
  rw [rhs,pair]
  simp only [value,cost,mul_neg,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,mul_comm (flag _ _) _]
  ring

theorem grade (hr : IsRankedDAG tail head) :
    ∃ w, ∀ j, 1 ≤ cost w (col tail head T M j) := by
  obtain ⟨r,hr⟩ := hr
  let z := fun v => -2 * (r v : ℝ)
  refine ⟨pack z z 1 1 1,fun j => ?_⟩
  have h (a : A) : (r (tail a) : ℝ) + 1 ≤ r (head a) := by exact_mod_cast hr a
  change 1 ≤ (fun i => cost (pack z z 1 1 1) (col tail head T M i)) j
  rw [pair_col]
  rcases j with a|a|a|a|a <;> simp [pack,blueCost,redCost,z] <;>
    linarith [h a,flag_nn T a,flag_nn M a]

theorem alternative (hr : IsRankedDAG tail head) (B R : V → ℝ) :
    Alternative.Solution (col tail head T M) (rhs T M L B R) ↔
      ∀ φ ψ μ τ β, Admissible tail head T M φ ψ μ τ β →
        0 ≤ value T M L φ ψ μ τ β B R := by
  obtain ⟨w,hw⟩ := grade tail head T M hr
  rw [Alternative.graded _ _ w hw]
  constructor
  · intro H f g h i j ha
    rw [← pair_rhs]
    apply H
    change ∀ k, 0 ≤ (fun q => cost (pack f g h i j) (col tail head T M q)) k
    rw [pair_col]
    rintro (a|a|a|a|a)
    · exact ha.blue a
    · exact ha.red a
    · exact ha.lower a
    · exact ha.thin a
    · exact ha.mid a
  · intro H v hv
    obtain ⟨f,g,h,i,j,rfl⟩ := unpack v
    change ∀ k, 0 ≤ (fun q => cost (pack f g h i j) (col tail head T M q)) k at hv
    rw [pair_col] at hv
    rw [pair_rhs]
    exact H f g h i j ⟨fun a => hv (.inr (.inr (.inl a))),
      fun a => hv (.inr (.inr (.inr (.inl a)))),
      fun a => hv (.inr (.inr (.inr (.inr a)))),fun a => hv (.inl a),
      fun a => hv (.inr (.inl a))⟩

omit [Fintype V] [DecidableEq A] in
theorem sum_inc (g : A → ℝ) (v : V) :
    (∑ a, g a * inc tail head a v) = div tail head g v := by
  simp [inc,mul_sub,Finset.sum_sub_distrib,mul_ite,div,Finset.sum_filter]

omit [Fintype V] in
theorem primal_rows (g r u v w : A → ℝ) :
    (fun i => ∑ j, pack g r u v w j * col tail head T M j i) =
      pack (div tail head g) (div tail head r)
        (fun a => u a - (g a + r a))
        (fun a => v a + flag T a * (g a + r a))
        (fun a => w a + flag M a * g a) := by
  funext i
  rcases i with x|x|x|x|x <;>
    simp [Fintype.sum_sum_type,pack,col,single,mul_ite,sum_inc] <;> ring

omit [Fintype V] in
theorem primal (B R : V → ℝ) :
    Alternative.Solution (col tail head T M) (rhs T M L B R) ↔
    ∃ g r : A → ℝ, (∀ a, 0 ≤ g a) ∧ (∀ a, 0 ≤ r a) ∧
      (∀ v, div tail head g v = B v) ∧ (∀ v, div tail head r v = R v) ∧
      (∀ a, (L a : ℝ) ≤ g a + r a) ∧ (∀ a, T a → g a + r a ≤ 1) ∧
      (∀ a, M a → g a ≤ 1) := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨g,r,u,v,w,rfl⟩ := unpack x
    have hr := funext he
    rw [primal_rows] at hr
    refine ⟨g,r,fun a => hx (.inl a),fun a => hx (.inr (.inl a)),
      fun z => congrFun hr (.inl z),fun z => congrFun hr (.inr (.inl z)),?_,?_,?_⟩
    · intro a
      have h : u a - (g a + r a) = -(L a : ℝ) := congrFun hr (.inr (.inr (.inl a)))
      have hu : 0 ≤ u a := hx (.inr (.inr (.inl a)))
      linarith
    · intro a ha
      have h : v a + flag T a * (g a + r a) = flag T a := congrFun hr (.inr (.inr (.inr (.inl a))))
      have hv : 0 ≤ v a := hx (.inr (.inr (.inr (.inl a))))
      rw [flag_of ha] at h
      linarith
    · intro a ha
      have h : w a + flag M a * g a = flag M a := congrFun hr (.inr (.inr (.inr (.inr a))))
      have hw : 0 ≤ w a := hx (.inr (.inr (.inr (.inr a))))
      rw [flag_of ha] at h
      linarith
  · rintro ⟨g,r,hg,hr,hB,hR,hl,ht,hm⟩
    let u := fun a => g a + r a - L a
    let v := fun a => flag T a - flag T a * (g a + r a)
    let w := fun a => flag M a - flag M a * g a
    refine ⟨pack g r u v w,?_,?_⟩
    · rintro (a|a|a|a|a)
      · exact hg a
      · exact hr a
      · exact sub_nonneg.mpr (hl a)
      · change 0 ≤ v a
        by_cases h : T a
        · simpa [v,flag_of h] using sub_nonneg.mpr (ht a h)
        · simp [v,flag_out h]
      · change 0 ≤ w a
        by_cases h : M a
        · simpa [w,flag_of h] using sub_nonneg.mpr (hm a h)
        · simp [w,flag_out h]
    · apply congrFun
      rw [primal_rows]
      funext i
      rcases i with a|a|a|a|a <;> simp [rhs,pack,u,v,w,hB,hR]


omit [DecidableEq A] in
theorem div_pairing (g : A → ℝ) :
    (∑ v, φ v * div tail head g v) = ∑ a, g a * (φ (tail a) - φ (head a)) := by
  simp_rw [← sum_inc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← cost_inc tail head φ a,cost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def penalty (g r : A → ℝ) (a : A) : ℝ :=
  g a * blueCost tail head T M φ μ τ β a +
  r a * redCost tail head T ψ μ τ a +
  flag T a * τ a * (1 - (g a + r a)) +
  flag M a * β a * (1 - g a)

omit [DecidableEq A] in
theorem identity (B R : V → ℝ) (g r : A → ℝ)
    (hB : ∀ v, div tail head g v = B v) (hR : ∀ v, div tail head r v = R v) :
    value T M L φ ψ μ τ β B R =
    ∑ a, (penalty tail head T M φ ψ μ τ β g r a + μ a * (g a + r a - L a)) := by
  unfold value
  simp_rw [← hB,← hR]
  rw [div_pairing,div_pairing,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold penalty blueCost redCost
  ring

omit [DecidableEq A] [DecidableEq V] [Fintype V] [Fintype A] in
theorem penalty_nonneg (hd : Admissible tail head T M φ ψ μ τ β) (g r : A → ℝ)
    (hg : ∀ a, 0 ≤ g a) (hr : ∀ a, 0 ≤ r a) (ht : ∀ a, T a → g a + r a ≤ 1)
    (hm : ∀ a, M a → g a ≤ 1) (a : A) :
    0 ≤ penalty tail head T M φ ψ μ τ β g r a := by
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hg a) (hd.blue a))
    (mul_nonneg (hr a) (hd.red a))) ?_) ?_
  · by_cases h : T a
    · exact mul_nonneg (mul_nonneg (flag_nn T a) (hd.thin a)) (sub_nonneg.mpr (ht a h))
    · simp [flag_out h]
  · by_cases h : M a
    · exact mul_nonneg (mul_nonneg (flag_nn M a) (hd.mid a)) (sub_nonneg.mpr (hm a h))
    · simp [flag_out h]

omit [DecidableEq A] in
theorem domination (B R : V → ℝ) (g r : A → ℝ)
    (hB : ∀ v, div tail head g v = B v) (hR : ∀ v, div tail head r v = R v) :
    value T M L φ ψ μ τ β B R < 0 ↔
    (∑ a, (penalty tail head T M φ ψ μ τ β g r a + μ a * max 0 (g a + r a - L a))) <
      ∑ a, μ a * max 0 ((L a : ℝ) - (g a + r a)) := by
  rw [identity tail head T M L φ ψ μ τ β B R g r hB hR]
  conv_rhs => rw [← sub_neg,← Finset.sum_sub_distrib]
  have he (a : A) :
      penalty tail head T M φ ψ μ τ β g r a + μ a * max 0 (g a + r a - L a) -
        μ a * max 0 ((L a : ℝ) - (g a + r a)) =
      penalty tail head T M φ ψ μ τ β g r a + μ a * (g a + r a - L a) := by
    by_cases h : (L a : ℝ) ≤ g a + r a
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  simp_rw [he]


end
end Msverify.K3.Q2.Dual
