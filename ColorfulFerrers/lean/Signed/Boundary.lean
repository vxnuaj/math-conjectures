import Signed.Faces

/-!
# Reduced oriented simplicial chains

A face with `k` vertices contributes one basis element in degree `k - 1`.
The color order orients every face of every subcomplex. The boundary
coefficient is computed by actual vertex deletion. The augmentation
takes a singleton to the empty face.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, DecidableEq (V i)]
  (e : I ≃ Fin (Fintype.card I)) (R : Type) [CommRing R]

/-- The exponent is the zero-based position in the induced color order. -/
def sign (s : Finset I) (i : I) : R :=
  (-1 : R) ^ (s.filter fun j => e j < e i).card

omit [DecidableEq I] in
theorem sign_full (i : I) : sign e R univ i = (-1 : R) ^ (e i).val := by
  have h : (univ.filter fun j => e j < e i).image e = Iio (e i) := by
    ext k
    obtain ⟨j,rfl⟩ := e.surjective k
    simp
  rw [sign, ← card_image_of_injective _ e.injective, h, Fin.card_Iio]

omit [DecidableEq I] in
theorem sign_sq (s : Finset I) (i : I) : sign e R s i * sign e R s i = 1 := by
  rw [sign,← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sign_erase_lt (s : Finset I) {i j : I} (hi : i ∈ s) (h : e i < e j) :
    sign e R (s.erase i) j = -sign e R s j := by
  unfold sign
  rw [filter_erase, ← card_erase_add_one (mem_filter.mpr ⟨hi,h⟩),pow_succ]
  simp

theorem sign_erase_gt (s : Finset I) {i j : I} (h : e j < e i) :
    sign e R (s.erase i) j = sign e R s j := by
  rw [sign,sign,filter_erase,erase_eq_of_notMem (by simp [not_lt.mpr h.le])]

theorem sign_cancel (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j) :
    sign e R s i * sign e R (s.erase i) j + sign e R s j * sign e R (s.erase j) i = 0 := by
  rcases lt_or_gt_of_ne (e.injective.ne h) with hlt | hlt
  · rw [sign_erase_lt e R s hi hlt,sign_erase_gt e R s hlt]
    ring
  · rw [sign_erase_gt e R s hlt,sign_erase_lt e R s hj hlt]
    ring

/-- The oriented incidence from `s` to `t`. -/
def incidence (s t : Finset (Sigma V)) : R :=
  ∑ v ∈ s, if s.erase v = t then sign e R (colors s) v.1 else 0

theorem incidence_erase {s : Finset (Sigma V)} {v : Sigma V} (h : v ∈ s) :
    incidence e R s (s.erase v) = sign e R (colors s) v.1 := by
  unfold incidence
  rw [sum_eq_single_of_mem v h]
  · simp
  · intro w hw ne
    exact if_neg ((erase_inj s hw).not.mpr ne)

theorem incidence_zero {s t : Finset (Sigma V)} (h : ¬ t ⊆ s) : incidence e R s t = 0 := by
  refine sum_eq_zero fun v _ => if_neg ?_
  rintro rfl
  exact h (erase_subset _ _)

theorem incidence_face (s : Finset I) (x : Point V) {i : I} (h : i ∈ s) :
    incidence e R (face s x) (face (s.erase i) x) = sign e R s i := by
  rw [← erase_face,incidence_erase e R (mem_face.mpr ⟨h,rfl⟩),colors_face]

variable [Nontrivial I] [∀ i, Fintype (V i)] (F : Finset (Point V))

/-- The reduced chains of the Mathlib complex `delta F`. -/
abbrev Chains (R : Type) (F : Finset (Point V)) (k : ℕ) := Face F k → R

def column {k : ℕ} (s : Face F k) : Chains R F (k-1) :=
  fun t => incidence e R s.val t.val

def differential (k : ℕ) : Chains R F k →ₗ[R] Chains R F (k-1) :=
  Fintype.linearCombination R (column e R F)

theorem differential_apply (k : ℕ) (f : Chains R F k) (t : Face F (k-1)) :
    differential e R F k f t = ∑ s, f s * incidence e R s.val t.val := by
  simp only [differential, Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,column]

theorem differential_basis {k : ℕ} (s : Face F k) :
    differential e R F k (Pi.basisFun R _ s) = column e R F s := by
  ext t
  rw [differential_apply,Pi.basisFun_apply]
  simp [Pi.single_apply,ite_mul,column]

/-- In the lowest nonnegative degree the boundary adds all coefficients. -/
theorem augmentation (f : Chains R F 1) (t : Face F 0) :
    differential e R F 1 f t = ∑ s, f s := by
  rw [differential_apply]
  apply sum_congr rfl
  intro s _
  obtain ⟨v,hv⟩ := card_eq_one.mp s.property.1
  rw [hv,card_eq_zero.mp t.property.1]
  simp [incidence,sign,colors,filter_singleton]

omit [∀ i, Fintype (V i)] in
theorem erase_mem {k : ℕ} (s : Face F k) (v : Sigma V) (hv : v ∈ s.val) :
    ∃ t : Face F (k-1), s.val.erase v = t.val := by
  refine ⟨⟨s.val.erase v, ?_, ?_⟩,rfl⟩
  · rw [card_erase_of_mem hv,s.property.1]
  · rcases s.property.2 with he | h
    · simp [he] at hv
    · exact or_iff_not_imp_left.mpr fun hne =>
        ((delta F).isRelLowerSet_faces h).2 (erase_subset _ _) (nonempty_iff_ne_empty.mpr hne)

theorem differential_column {k : ℕ} (s : Face F k) (u : Face F (k-1-1)) :
    differential e R F (k-1) (column e R F s) u =
    ∑ v ∈ s.val, sign e R (colors s.val) v.1 * incidence e R (s.val.erase v) u.val := by
  rw [differential_apply]
  simp only [column]
  conv_lhs =>
    arg 2
    ext t
    lhs
    unfold incidence
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨t,ht⟩ := erase_mem F s v hv
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [ht]
  · intro w _ hw
    rw [if_neg (fun h => hw (Subtype.ext (h.symm.trans ht))),zero_mul]

omit [Fintype I] [Nontrivial I] [∀ i, Fintype (V i)] in
theorem colors_erase {s : Finset (Sigma V)} (h : Colorful s) {v : Sigma V} (hv : v ∈ s) :
    colors (s.erase v) = (colors s).erase v.1 := by
  ext k
  rw [colors,colors,mem_image,mem_erase,mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨ne,hm⟩ := mem_erase.mp hw
    exact ⟨fun e => ne (h hm hv e),w,hm,rfl⟩
  · rintro ⟨ne,w,hw,rfl⟩
    exact ⟨w,mem_erase.mpr ⟨fun e => ne (congrArg Sigma.fst e), hw⟩,rfl⟩

theorem double_deletion {k : ℕ} (s : Face F k) :
    differential e R F (k-1) (column e R F s) = 0 := by
  have hc : Colorful s.val := by
    rcases s.property.2 with h | h
    · simp [h,Colorful]
    · exact h.2.1
  ext u
  rw [differential_column,Pi.zero_apply]
  let f := fun p : Sigma V × Sigma V =>
    if p.2 ≠ p.1 ∧ (s.val.erase p.1).erase p.2 = u.val then
      sign e R (colors s.val) p.1.1 * sign e R ((colors s.val).erase p.1.1) p.2.1
    else 0
  have he : ∑ p ∈ s.val ×ˢ s.val, f p = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨v,w⟩ hp
      obtain ⟨hv, hw⟩ := mem_product.mp hp
      by_cases h : w = v
      · subst w
        simp [f]
      have hvw : (s.val.erase w).erase v = (s.val.erase v).erase w := erase_right_comm
      by_cases hs : (s.val.erase v).erase w = u.val
      · have hn : v.1 ≠ w.1 := fun e => h (hc hw hv e.symm)
        simp only [f,Prod.swap_prod_mk,hvw,hs,h,Ne.symm h,
          ne_eq,not_false_eq_true, and_self,if_true]
        exact sign_cancel e R _ (mem_image_of_mem Sigma.fst hv)
          (mem_image_of_mem Sigma.fst hw) hn
      · simp [f,hvw,hs]
    · rintro ⟨v,w⟩ _ hn he
      have hw : w = v := congrArg Prod.fst he
      simp [f,hw] at hn
    · intro p hp
      simpa [mem_product, and_comm] using hp
    · exact fun _ _ => rfl
  rw [sum_product] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun v hv => ?_
  rw [incidence,mul_sum,← sum_erase _ (a := v) (f := fun w => f (v,w)) (by simp [f])]
  refine sum_congr rfl fun w hw => ?_
  simp [f, (mem_erase.mp hw).1, colors_erase hc hv,mul_ite]

/-- Two consecutive reduced simplicial boundaries compose to zero. -/
theorem differential_squared (k : ℕ) :
    (differential e R F (k-1)).comp (differential e R F k) = 0 := by
  apply (Pi.basisFun R (Face F k)).ext
  intro s
  rw [LinearMap.comp_apply,differential_basis,double_deletion,LinearMap.zero_apply]

end Ferrers.Signed
