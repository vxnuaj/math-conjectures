import SlotTilt
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} [Fintype α] {μ : ℝ} {p : Fin m → α → ℝ}
  {X : Fin m → α → Param n} {g : Fin m → α → ℝ} {a : Param n}

def free (X : Fin m → α → Param n) (g : Fin m → α → ℝ) (μ : ℝ) (a : Param n) :=
  μ * len a + ∑ j, log (part μ (X j) (g j) a)

def baseline (p g : Fin m → α → ℝ) :=
  Assignment.entropy (fun _ => univ) p + Assignment.target (fun _ => univ) p g

theorem lower (hp : ∀ j, OnSet univ (p j)) (z : ∀ j, mean (p j) (X j) = 0)
    (g : Fin m → α → ℝ) (μ : ℝ) (a : Param n) : μ * len a + baseline p g ≤ free X g μ a := by
  simp only [baseline,Assignment.entropy,Assignment.target,← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun j _ => slot (hp j) (z j) μ (g j) a)

theorem coercive {F : Param n → ℝ} (c : Continuous F)
    {C : ℝ} (hm : 0 < μ) (h : ∀ x, μ * len x + C ≤ F x) :
    ∃ a, ∀ x, F a ≤ F x := by
  let r := (F 0-C)/μ+1
  let u : Param n := fun _ => r
  have box (x : Param n) (hx : F x ≤ F 0) : x ∈ Set.Icc (-u) u := by
    have e := (le_div_iff₀' hm).mpr (show μ * len x ≤ F 0-C by linarith [h x])
    rw [lenSum] at e
    have b (i : Fin n) : x i ^ 2 ≤ (F 0-C)/μ :=
      (single_le_sum (f := fun k => x k^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans e
    exact ⟨fun i => show -r ≤ x i by unfold r; nlinarith [b i,sq_nonneg (x i+1)],
      fun i => show x i ≤ r by unfold r; nlinarith [b i,sq_nonneg (x i-1)]⟩
  obtain ⟨a,_,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨_,box 0 le_rfl⟩ c.continuousOn
  refine ⟨a,fun x => ?_⟩
  rcases le_total (F x) (F 0) with e|e
  · exact minimal (box x e)
  exact (minimal (box 0 le_rfl)).trans e

variable [Nonempty α]

theorem freeContinuous (X : Fin m → α → Param n) (g : Fin m → α → ℝ) (μ : ℝ) :
    Continuous (free X g μ) := by
  unfold free
  refine Continuous.add ?_ (continuous_finsetSum _ fun j _ => ?_)
  · simp only [lenSum]
    fun_prop
  exact (show Continuous (part μ (X j) (g j)) by unfold part factor dotProduct; fun_prop).log
    fun a => (partPos _ _ _ a).ne'

omit [Fintype α] [Nonempty α] in
theorem factorDeriv (X : α → Param n) (g : α → ℝ) (μ : ℝ) (a : Param n) (k : Fin n)
    (i : α) : HasDerivAt (fun s => factor μ X g (a+Pi.single k s) i)
      (-(2*μ)*X i k*factor μ X g a i) 0 := by
  have e : (fun s => factor μ X g (a+Pi.single k s) i) =
      fun s => exp ((g i-2*μ*(a ⬝ᵥ X i)) + s*(-(2*μ)*X i k)) := by
    ext s
    simp only [factor,add_dotProduct,single_dotProduct]
    congr 1
    ring
  rw [e]
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const (-(2*μ)*X i k)).const_add
    (g i-2*μ*(a ⬝ᵥ X i))).exp
  convert d using 1
  simp [factor,mul_comm]

theorem logDeriv (X : α → Param n) (g : α → ℝ) (μ : ℝ) (a : Param n) (k : Fin n) :
    HasDerivAt (fun s => log (part μ X g (a+Pi.single k s)))
      (-(2*μ)*mean (tilted μ X g a) X k) 0 := by
  have d := HasDerivAt.fun_sum (A := fun i s => factor μ X g (a+Pi.single k s) i)
    (u := univ) (fun i _ => factorDeriv X g μ a k i)
  have l := d.log (by simpa [part] using (partPos μ X g a).ne')
  convert l using 1
  · rfl
  simp only [Pi.single_zero,add_zero,meanApply,tilted,mul_sum,sum_div,part]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype α] [Nonempty α] in
theorem moveDeriv (μ : ℝ) (a : Param n) (k : Fin n) :
    HasDerivAt (fun s => μ * len (a+Pi.single k s)) (2*μ*a k) 0 := by
  have e : (fun s => μ * len (a+Pi.single k s)) =
      fun s => μ*(len a + s*(2*a k) + s*s) := by
    ext s
    simp only [len,add_dotProduct,dotProduct_add,single_dotProduct,dotProduct_single,
      Pi.add_apply,Pi.single_eq_same]
    ring
  rw [e]
  have d := hasDerivAt_id' (0:ℝ)
  convert (((d.mul_const (2*a k)).const_add (len a)).add (d.mul d)).const_mul μ using 1 <;> first | rfl | ring

theorem stationary (hp : ∀ j, OnSet univ (p j)) (z : ∀ j, mean (p j) (X j) = 0)
    (g : Fin m → α → ℝ) (h : 0 ≤ μ) :
    ∃ a, ∑ j, mean (tilted μ (X j) (g j) a) (X j) = a := by
  rcases h.eq_or_lt with e|pos
  · subst μ
    refine ⟨∑ j, mean (tilted 0 (X j) (g j) 0) (X j),?_⟩
    unfold tilted part factor
    simp
  obtain ⟨a,min⟩ := coercive (freeContinuous X g μ) pos (lower hp z g μ)
  refine ⟨a,?_⟩
  ext k
  have loc : IsLocalMin (fun t => free X g μ (a+Pi.single k t)) 0 := by
    filter_upwards with t
    change free X g μ (a+Pi.single k 0) ≤ free X g μ (a+Pi.single k t)
    rw [Pi.single_zero,add_zero]
    exact min _
  have e := loc.hasDerivAt_eq_zero ((moveDeriv μ a k).add
    (HasDerivAt.fun_sum (u := univ) (A := fun j t => log (part μ (X j) (g j) (a+Pi.single k t)))
      (fun j _ => logDeriv _ _ _ _ _)))
  rw [← mul_sum] at e
  rw [Finset.sum_apply]
  apply mul_left_cancel₀ pos.ne'
  linarith only [e]
end Mass.Bridge
