import Partition
import Mathlib.Topology.Sion
noncomputable section
open Finset Real
namespace Mass.Assignment
variable {α β J : Type} {T : Finset α}

def laws (T : Finset α) : Set (α → ℝ) := {q | OnSet T q}
theorem compactLaws (T : Finset (α)) : IsCompact (laws T) := by
  have eq : laws T = Set.Icc 0 1 ∩
      ({q | ∑ x ∈ T, q x = (1:ℝ)} ∩ ⋂ x ∉ T, {q | q x = 0}) := by
    ext q
    simp only [laws,Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter,Set.mem_Icc]
    refine ⟨fun h => ⟨⟨h.nn,fun x => ?_⟩,h.norm,h.off⟩,fun h => ⟨h.1.1,h.2.2,h.2.1⟩⟩
    change q x ≤ 1
    by_cases e : x ∈ T
    · exact (single_le_sum (fun i _ => h.nn i) e).trans h.norm.le
    rw [h.off _ e]; norm_num
  rw [eq]
  exact isCompact_Icc.inter_right ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const))

theorem convexLaws (T : Finset (α)) : Convex ℝ (laws T) := by
  intro u hu v hv a b ha hb h
  change OnSet T u at hu
  change OnSet T v at hv
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hu.nn x)) (mul_nonneg hb (hv.nn x)),
    fun x hx => ?_,?_⟩
  · simp [hu.off _ hx,hv.off _ hx]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    hu.norm,hv.norm,mul_one,h]


variable [Fintype J] {S : J → Finset β} {p : J → β → ℝ} {f : α → J → β}

def target (S : J → Finset β) (p g : J → β → ℝ) : ℝ :=
  ∑ j, ∑ y ∈ S j, g j y * p j y

def value (T : Finset α) (f : α → J → β) (q : α → ℝ) (g : J → β → ℝ) : ℝ :=
  ∑ x ∈ T, (∑ j, g j (f x j)) * q x

def loss (T : Finset α) (f : α → J → β) (S : J → Finset β)
    (p : J → β → ℝ) (q : α → ℝ) (g : J → β → ℝ) : ℝ :=
  -Hfin T q + target S p g - value T f q g

theorem convexLoss (g : J → β → ℝ) :
    ConvexOn ℝ (laws T) (fun q => loss T f S p q g) := by
  refine ⟨convexLaws _,?_⟩
  intro u hu v hv a b ha hb h
  change OnSet T u at hu
  change OnSet T v at hv
  have H : a*Hfin T u + b*Hfin T v ≤ Hfin T (a • u + b • v) := by
    rw [Hfin,Hfin,Hfin,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ =>
      concaveOn_negMulLog.2 (show u x ∈ Set.Ici (0:ℝ) from hu.nn x)
        (show v x ∈ Set.Ici (0:ℝ) from hv.nn x) ha hb h
  have e : value T f (a • u + b • v) g = a*value T f u g+b*value T f v g := by
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
      (sum_congr rfl fun _ _ => by ring)
  simp only [loss,smul_eq_mul,e]
  linarith only [H,congrArg (fun x => x * target S p g) h]

theorem concaveLoss (q : α → ℝ) :
    ConcaveOn ℝ Set.univ (loss T f S p q) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b _ _ h
  have e : value T f q (a • u + b • v) = a*value T f q u+b*value T f q v := by
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      add_mul,mul_assoc]
  have t : target S p (a • u + b • v) = a*target S p u+b*target S p v := by
    simp only [target,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      add_mul,mul_assoc]
  simp only [loss,smul_eq_mul,e,t]
  linarith only [congrArg (fun x => x * Hfin T q) h]

theorem dual {C : ℝ} (h : ∀ g, ∃ q ∈ laws T, loss T f S p q g ≤ C) :
    ∃ q ∈ laws T, ∀ g, loss T f S p q g ≤ C := by
  have c (g : J → β → ℝ) : Continuous (fun q => loss T f S p q g) := by
    change Continuous (fun q => -(∑ x ∈ T, negMulLog (q x)) + target S p g - value T f q g)
    unfold value
    fun_prop
  have d (q : α → ℝ) : Continuous (loss T f S p q) := by unfold loss target value; fun_prop
  obtain ⟨q,hq,_⟩ := h 0
  by_contra! bad
  let U (g : J → β → ℝ) := {x | C < loss T f S p x g}
  obtain ⟨s,hs⟩ := (compactLaws T).elim_finite_subcover U
    (fun g => isOpen_lt continuous_const (c _)) fun x hx => by
      obtain ⟨g,e⟩ := bad x hx
      exact Set.mem_iUnion.mpr ⟨g,e⟩
  obtain ⟨g,_,z⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := loss T f S p) ⟨q,hq⟩ (compactLaws T)
    (fun g _ => (c g).continuousOn.lowerSemicontinuousOn)
    (fun g _ => (convexLoss g).quasiconvexOn)
    convex_univ (fun x _ => (d x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (concaveLoss x).quasiconcaveOn)
    (convexLaws _) s.finite_toSet (Set.subset_univ _) (t := C) (by
      intro x hx
      obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact ⟨j,hj,hx⟩)
  obtain ⟨w,hw,ok⟩ := h g
  exact (z w hw).not_ge ok
end Mass.Assignment
