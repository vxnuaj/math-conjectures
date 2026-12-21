import Enumeration.Singular

/-!
# The exact two-slice ratio
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [LinearOrder J]

omit [LinearOrder J] in
theorem prod_support (f : J → ℝ) {a b : J} (ne : a ≠ b)
    (h : ∀ j, j ≠ a → j ≠ b → f j = 1) :
    ∏ j, f j = f a * f b := by
  classical
  rw [← prod_subset (subset_univ ({a,b} : Finset J)), Finset.prod_pair ne]
  intro j _ hj
  simp only [mem_insert, mem_singleton, not_or] at hj
  exact h j hj.1 hj.2

omit [LinearOrder J] in
theorem sum_support {M : Type} [AddCommMonoid M] (f : J → M) {a b : J} (ne : a ≠ b)
    (h : ∀ j, j ≠ a → j ≠ b → f j = 0) :
    ∑ j, f j = f a + f b := by
  classical
  rw [← sum_subset (subset_univ ({a,b} : Finset J)), sum_pair ne]
  intro j _ hj
  simp only [mem_insert, mem_singleton, not_or] at hj
  exact h j hj.1 hj.2

variable (W : Matrix X X ℝ) (S : J → Finset X) {a b : J}

theorem pair_factor (ne : a ≠ b) (h : ∀ j, j ≠ a → j ≠ b → S j = ∅)
    (ha : Free W (S a)) (hb : Free W (S b)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (s : ℝ) (hs : s * ((1-p a)*(1-p b)) = p a*p b) :
    (stack p S (Wᴴ * W)).det =
      vol W (S a) * vol W (S b) * vert S p * (1 - s • overlap W (S a) (S b)).det := by
  have fr (j) : Free W (S j) := by
    by_cases ja : j = a
    · exact ja.symm ▸ ha
    by_cases jb : j = b
    · exact jb.symm ▸ hb
    rw [h j ja jb]
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    rw [det_isEmpty]
    exact one_ne_zero
  have d : (∏ j, vol W (S j)) = vol W (S a) * vol W (S b) :=
    prod_support _ ne fun j ja jb => by rw [h j ja jb, vol, det_isEmpty]
  have m : mix (fun j => spanP W (S j)) p = p a • spanP W (S a) + p b • spanP W (S b) := by
    refine sum_support _ ne fun j ja jb => ?_
    dsimp only
    rw [h j ja jb]
    ext
    simp [spanP, proj, Matrix.mul_apply]
  have v : vert S p = vert S (dual a b (p a) (p b)) := by
    refine prod_congr rfl fun x _ => congrArg (fun t : ℝ => 1-t) ?_
    refine sum_congr rfl fun j _ => ?_
    by_cases ja : j = a
    · simp [ja, dual, bump, ne]
    by_cases jb : j = b
    · simp [jb, dual, bump, ne.symm]
    simp [h j ja jb]
  rw [stack_factor W S fr p hp, d, m, pair_det W ha hb _ _ s hs, v, dual_vert S a b _ _ s hs,
    mul_assoc (vol W (S a) * vol W (S b))]

/-- The chord comparison keeps both original slice ratios in its first term. -/
theorem pair_chord (A B : Finset X) (ha : Free W A) (hb : Free W B)
    (H K : ℝ) (hH : 0 < H) (hK : 0 < K) (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) :
    vol W A / H * (vol W B / K) * (1 - s • overlap W A B).det ≤
      (1-s) * (vol W A / H * (vol W B / K)) +
        s * (vol W (A ∪ B) * vol W (A ∩ B) / (H*K)) := by
  obtain ⟨l,r⟩ := compression (residual_proj W ha
    (show A ∩ B ⊆ A from inter_subset_left)) (proj_cut W hb).1
  have ch : (1 - s • overlap W A B).det ≤ 1 - s * (1 - (1-overlap W A B).det) :=
    (spectral_chord _ l r).2 s lo hi
  have nn : 0 ≤ vol W A / H * (vol W B / K) :=
    mul_nonneg (div_nonneg (PosDef.det_pos ha).le hH.le) (div_nonneg (PosDef.det_pos hb).le hK.le)
  refine (mul_le_mul_of_nonneg_left ch nn).trans_eq ?_
  rw [← overlap_eq W ha hb]
  ring

theorem pair_ratio (ne : a ≠ b) (h : ∀ j, j ≠ a → j ≠ b → S j = ∅)
    (ha : Free W (S a)) (hb : Free W (S b)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hv : 0 < vert S p) (s : ℝ) (hs : s * ((1-p a)*(1-p b)) = p a*p b)
    (lo : 0 ≤ s) (hi : s ≤ 1) (H K : ℝ) (hH : 0 < H) (hK : 0 < K) :
    let C := cross W (S a) (S b) ha hb
    let R := (stack p S (Wᴴ * W)).det / (H*K*vert S p)
    let r := vol W (S a) / H * (vol W (S b) / K)
    R = r * ∏ i, (1 - s * singular C i ^ 2) ∧
    R ≤ (1-s) * r + s * (vol W (S a ∪ S b) * vol W (S a ∩ S b) / (H*K)) := by
  dsimp only
  have eq : (stack p S (Wᴴ * W)).det / (H*K*vert S p) =
      vol W (S a) / H * (vol W (S b) / K) * (1 - s • overlap W (S a) (S b)).det := by
    rw [pair_factor W S ne h ha hb p hp s hs, mul_right_comm _ (vert S p),
      mul_div_mul_right _ _ hv.ne', div_mul_div_comm, div_mul_eq_mul_div]
  rw [eq]
  exact ⟨congrArg _ (overlap_singular W _ _ ha hb s), pair_chord W _ _ ha hb H K hH hK s lo hi⟩

end Ferrers.Enumeration
