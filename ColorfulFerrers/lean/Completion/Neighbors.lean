import Bipartite.Laplacian
import Enumeration.Complete
import Ferrers

/-! Line factors are normalized neighbor masses. The graph has *all*
vertices in the two given parts, even if some are isolated. -/
noncomputable section
open Finset Function Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Live (E : Finset (A × B)) := ∀ v, 0 < (graph E).degree v

theorem left_one (E : Finset (A × B)) (a : A) :
    leftMass (fun _ => 1) E a = ((graph E).degree (inl a) : ℝ) := by
  simp only [leftMass,sum_const,nsmul_eq_mul,mul_one,← left_degree]
  congr 1
  refine card_bij (fun b _ => (a,b)) (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).2,rfl⟩)
    (fun b _ c _ h => congrArg Prod.snd h) ?_
  rintro ⟨c,b⟩ h
  obtain ⟨ht,rfl⟩ := mem_filter.mp h
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem right_one (E : Finset (A × B)) (b : B) :
    rightMass (fun _ => 1) E b = ((graph E).degree (inr b) : ℝ) := by
  simp only [rightMass,sum_const,nsmul_eq_mul,mul_one,← right_degree]
  congr 1
  refine card_bij (fun a _ => (a,b)) (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩)
    (fun a _ c _ h => congrArg Prod.fst h) ?_
  rintro ⟨a,c⟩ h
  obtain ⟨ht,rfl⟩ := mem_filter.mp h
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem live_iff (E : Finset (A × B)) :
    Live E ↔ (∀ a, ∃ b, (a,b) ∈ E) ∧ (∀ b, ∃ a, (a,b) ∈ E) := by
  simp only [Live,Sum.forall,← left_degree,← right_degree,card_pos,Finset.Nonempty,
    Prod.exists,mem_filter]
  aesop

def volume (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  (∏ a, leftMass y E a) * ∏ b, rightMass x E b

theorem volume_pos {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
    (E : Finset (A × B)) : 0 < volume x y E ↔ Live E := by
  rw [volume, live_iff]
  constructor
  · intro h
    have nz := mul_ne_zero_iff.mp h.ne'
    constructor
    · intro a
      by_contra! ha
      exact nz.1 (prod_eq_zero (mem_univ a) (by simp [leftMass,ha]))
    intro b
    by_contra! hb
    exact nz.2 (prod_eq_zero (mem_univ b) (by simp [rightMass,hb]))
  rintro ⟨l,r⟩
  exact mul_pos
    (prod_pos fun a _ => sum_pos (fun b _ => hy b)
      (by simpa only [filter_nonempty_iff,mem_univ,true_and] using l a))
    (prod_pos fun b _ => sum_pos (fun a _ => hx a)
      (by simpa only [filter_nonempty_iff,mem_univ,true_and] using r b))

theorem volume_nn {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
    (E : Finset (A × B)) : 0 ≤ volume x y E :=
  mul_nonneg (prod_nonneg fun _ _ => sum_nonneg fun b _ => (hy b).le)
    (prod_nonneg fun _ _ => sum_nonneg fun a _ => (hx a).le)

variable [Nonempty A] [Nonempty B]
variable {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)

omit [DecidableEq A] in
theorem total_pos {f : A → ℝ} (hf : ∀ a, 0 < f a) : 0 < ∑ a, f a :=
  sum_pos (fun a _ => hf a) univ_nonempty

omit [DecidableEq A] in
theorem remaining {f : A → ℝ} (hf : ∀ a, 0 < f a) (P : A → Prop) [DecidablePred P] :
    1 - (∑ a, if ¬P a then f a / (∑ b, f b) else 0) =
      (∑ a ∈ univ.filter P, f a) / ∑ b, f b := by
  rw [← sum_filter,← sum_div,sub_eq_iff_eq_add,← add_div,
    sum_filter_add_sum_filter_not,div_self (total_pos hf).ne']

theorem factor_true (E : Finset (A × B)) (p : Point (Label A B)) :
    lineMass (normal (weight x y) (weight_pos hx hy)) (omitted E) true p =
      leftMass y E (p false) / ∑ b, y b := by
  simpa only [lineMass,omitted,update_self,update_of_ne Bool.false_ne_true,normal,
    weight,leftMass] using remaining hy (fun b => (p false,b) ∈ E)

theorem factor_false (E : Finset (A × B)) (p : Point (Label A B)) :
    lineMass (normal (weight x y) (weight_pos hx hy)) (omitted E) false p =
      rightMass x E (p true) / ∑ a, x a := by
  simpa only [lineMass,omitted,update_self,update_of_ne (Ne.symm Bool.false_ne_true),normal,
    weight,rightMass] using remaining hx (fun a => (a,p true) ∈ E)

theorem degree_factors (o : Point (Label A B)) (E : Finset (A × B)) :
    density (normal (weight x y) (weight_pos hx hy)) o univ (omitted E) =
      (∏ a, leftMass y E a / ∑ b, y b) * ∏ b, rightMass x E b / ∑ a, x a := by
  rw [← Hbox_eq,Hbox,Fintype.prod_bool]
  simp_rw [factor_true hx hy, factor_false hx hy]
  apply congrArg₂ (· * ·)
  · refine prod_bij (fun p _ => p false) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro u hu v hv eq
      simp [on_grid] at hu hv
      funext i
      cases i
      · exact eq
      · exact hu.trans hv.symm
    intro a _
    exact ⟨points A B (a,o true),by simp [on_grid],rfl⟩
  refine prod_bij (fun p _ => p true) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro u hu v hv eq
    simp [on_grid] at hu hv
    funext i
    cases i
    · exact hu.trans hv.symm
    · exact eq
  intro b _
  exact ⟨points A B (o false,b),by simp [on_grid],rfl⟩

theorem graph_density (o : Point (Label A B)) (E : Finset (A × B)) :
    density (normal (weight x y) (weight_pos hx hy)) o univ (omitted E) =
      volume x y E / ((∑ a, x a)^Fintype.card B * (∑ b, y b)^Fintype.card A) := by
  rw [degree_factors hx hy,prod_div_distrib,prod_div_distrib,prod_const,prod_const,
    card_univ,card_univ,div_mul_div_comm,mul_comm ((∑ b, y b)^_),volume]

theorem density_live (o : Point (Label A B)) (E : Finset (A × B)) :
    0 < density (normal (weight x y) (weight_pos hx hy)) o univ (omitted E) ↔ Live E := by
  rw [graph_density hx hy,lt_div_iff₀ (mul_pos (pow_pos (total_pos hx) _) (pow_pos (total_pos hy) _)),
    zero_mul,volume_pos hx hy]

end Ferrers.Bipartite
