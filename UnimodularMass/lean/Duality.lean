import Jensen
import Mathlib.Topology.Sion

noncomputable section
open Finset Real Filter Matrix
open scoped Matrix
namespace Mass.Dual
variable {n : ℕ} {T B : Finset (Vec n)} {p : Vec n → ℝ}

def laws (T : Finset (Vec n)) : Set (Vec n → ℝ) := {q | OnSet T q}
abbrev Pot (n : ℕ) := Fin n → ℝ → ℝ
def cone (n : ℕ) : Set (Pot n) := {g | ∀ i, ConvexOn ℝ Set.univ (g i)}
def V (g : Pot n) (x : Vec n) := ∑ i, g i (x i)
def E (B : Finset (Vec n)) (p : Vec n → ℝ) (g : Pot n) :=
  ∑ x ∈ B, V g x * p x
def loss (T B : Finset (Vec n)) (p q : Vec n → ℝ) (g : Pot n) :=
  -Hfin T q + E T q g - E B p g

theorem compactLaws (T : Finset (Vec n)) : IsCompact (laws T) := by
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

theorem convexLaws (T : Finset (Vec n)) : Convex ℝ (laws T) := by
  intro u hu v hv a b ha hb h
  change OnSet T u at hu
  change OnSet T v at hv
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hu.nn x)) (mul_nonneg hb (hv.nn x)),
    fun x hx => ?_,?_⟩
  · simp [hu.off _ hx,hv.off _ hx]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    hu.norm,hv.norm,mul_one,h]

theorem convexCone (n : ℕ) : Convex ℝ (cone n) := by
  intro u hu v hv a b ha hb _ i
  exact ((hu i).smul ha).add ((hv i).smul hb)

theorem convexLoss (T B : Finset (Vec n)) (p : Vec n → ℝ) (g : Pot n) :
    ConvexOn ℝ (laws T) (fun q => loss T B p q g) := by
  refine ⟨convexLaws _,?_⟩
  intro u hu v hv a b ha hb h
  change OnSet T u at hu
  change OnSet T v at hv
  have H : a*Hfin T u + b*Hfin T v ≤ Hfin T (a • u + b • v) := by
    rw [Hfin,Hfin,Hfin,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ =>
      concaveOn_negMulLog.2 (show u x ∈ Set.Ici (0:ℝ) from hu.nn x)
        (show v x ∈ Set.Ici (0:ℝ) from hv.nn x) ha hb h
  have e : E T (a • u + b • v) g = a*E T u g+b*E T v g := by
    simp only [E,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
      (sum_congr rfl fun _ _ => by ring)
  simp only [loss,smul_eq_mul,e]
  linarith only [H,congrArg (fun x => x * E B p g) h]

theorem concaveLoss (T B : Finset (Vec n)) (p q : Vec n → ℝ) :
    ConcaveOn ℝ (cone n) (loss T B p q) := by
  refine ⟨convexCone _,?_⟩
  intro u _ v _ a b _ _ h
  have e (s : Finset (Vec n)) (w : Vec n → ℝ) :
      E s w (a • u + b • v) = a*E s w u+b*E s w v := by
    simp only [E,V,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      add_mul,mul_assoc]
  simp only [loss,smul_eq_mul,e]
  linarith only [congrArg (fun x => x * Hfin T q) h]

theorem dual {C : ℝ} (h : ∀ g ∈ cone n, ∃ q ∈ laws T, loss T B p q g ≤ C) :
    ∃ q ∈ laws T, ∀ g ∈ cone n, loss T B p q g ≤ C := by
  have c (g : Pot n) : Continuous (fun q => loss T B p q g) := by
    change Continuous (fun q => -(∑ x ∈ T, negMulLog (q x)) + E T q g - E B p g)
    unfold E
    fun_prop
  have d (q : Vec n → ℝ) : Continuous (loss T B p q) := by unfold loss E V; fun_prop
  have zero : (0 : Pot n) ∈ cone n := fun _ => convexOn_const _ convex_univ
  obtain ⟨q,hq,_⟩ := h _ zero
  by_contra! bad
  let U (g : cone n) := {x | C < loss T B p x g}
  obtain ⟨s,hs⟩ := (compactLaws T).elim_finite_subcover U
    (fun g => isOpen_lt continuous_const (c _)) fun x hx => by
      obtain ⟨g,hg,e⟩ := bad x hx
      exact Set.mem_iUnion.mpr ⟨⟨g,hg⟩,e⟩
  obtain ⟨g,hg,z⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := loss T B p) ⟨q,hq⟩ (compactLaws T)
    (fun g _ => (c g).continuousOn.lowerSemicontinuousOn)
    (fun g _ => (convexLoss T B p g).quasiconvexOn)
    (convexCone n) (fun x _ => (d x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (concaveLoss T B p x).quasiconcaveOn)
    (convexLaws _) (s.finite_toSet.image Subtype.val)
    (by rintro _ ⟨a,_,rfl⟩; exact a.property) (t := C) (by
      intro x hx
      obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact ⟨j.val,⟨j,hj,rfl⟩,hx⟩)
  obtain ⟨w,hw,ok⟩ := h g hg
  exact (z w hw).not_ge ok
end Mass.Dual
