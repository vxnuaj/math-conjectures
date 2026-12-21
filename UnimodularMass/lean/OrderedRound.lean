import FiberProjection

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {p q : Vec n → ℝ} {l u : Vec n} {b : Vec r}

def dimLoss (d : ℕ) := ((d - 1 : ℕ) : ℝ) * log 2

theorem integerLower {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a : ℤ) :
    ∃ t c : ℝ, (∀ j : ℤ, t*j+c ≤ f j) ∧
      ∀ j : ℤ, a ≤ j → j ≤ a+1 → f j = t*j+c := by
  let t := f ((a:ℝ)+1) - f a
  refine ⟨t,f a - t*a,fun j => ?_,fun j h k => ?_⟩
  · have sec (j k : ℤ) (ja : j ≠ a) (ka : k ≠ a) (jk : j ≤ k) :
        (f j-f a)/((j:ℝ)-a) ≤ (f k-f a)/((k:ℝ)-a) :=
      hf.secant_mono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
        (by exact_mod_cast ja) (by exact_mod_cast ka) (by exact_mod_cast jk)
    rcases lt_trichotomy j a with lt|rfl|gt
    · have h := sec j (a+1) lt.ne (by omega) (by omega)
      simp only [Int.cast_add,Int.cast_one,add_sub_cancel_left,div_one] at h
      unfold t
      linarith [(div_le_iff_of_neg (sub_neg.mpr (Int.cast_lt.mpr lt))).mp h]
    · linarith
    have h := sec (a+1) j (by omega) gt.ne' (by omega)
    simp only [Int.cast_add,Int.cast_one,add_sub_cancel_left,div_one] at h
    unfold t
    linarith [(le_div_iff₀ (sub_pos.mpr (Int.cast_lt.mpr gt))).mp h]
  rcases (show j = a ∨ j = a+1 by omega) with rfl|rfl
  · ring
  unfold t; push_cast; ring

theorem roundedLaw (integral : BoxIntegral A l u b)
    (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b) :
    ∃ q, OnSet (Icc l u) q ∧ (∀ x, A *ᵥ x ≠ b → q x = 0) ∧
      boxOrder (Icc l u) p q ∧ bary (Icc l u) q = bary (Icc l u) p ∧
      ∀ x, q x ≠ 0 → ∀ i, ⌊bary (Icc l u) p i⌋ ≤ x i ∧ x i ≤ ⌈bary (Icc l u) p i⌉ := by
  obtain ⟨q,hq,sub,m,near⟩ := decomposition integral (baryMem hp hm)
  refine ⟨q,hq,sub,?_,m,near⟩
  intro i f hf
  obtain ⟨t,c,lo,hi⟩ := integerLower hf ⌊bary (Icc l u) p i⌋
  have eq (x) (_ : x ∈ Icc l u) : f (x i) * q x = (t*x i+c)*q x := by
    by_cases z : q x = 0
    · simp [z]
    have h := near x z i
    rw [hi _ h.1 (h.2.trans (Int.ceil_le_floor_add_one _))]
  rw [sum_congr rfl eq]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := Icc l u)
    (fun x _ => mul_le_mul_of_nonneg_right (lo (x i)) (hp.nn x)))
  have e := congrFun m i
  unfold bary at e
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hp.norm,hq.norm,e]

theorem entropyNonneg {B : Finset (Vec n)} (h : OnSet B q) : 0 ≤ Hfin B q :=
  sum_nonneg fun x hx => negMulLog_nonneg (h.nn x)
    ((single_le_sum (fun y _ => h.nn y) hx).trans h.norm.le)

theorem dimZero (integral : BoxIntegral A l u b)
    (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b)
    (h : centralDim A l u b = 0) : balanceAt A (Icc l u) b p 0 := by
  obtain ⟨J,c,inj⟩ := projection hp hm
  have je : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h ▸ c))
  obtain ⟨q,hq,sub,ord,_⟩ := roundedLaw integral hp hm
  refine ⟨q,hq,sub,ord,?_⟩
  suffices e : Hcond A (Icc l u) p = 0 by rw [e,sub_zero]; exact entropyNonneg hq
  rw [Dual.sumEnergy]
  apply sum_eq_zero
  intro x hx
  by_cases z : p x = 0
  · simp [z]
  have eq : fiber A (Icc l u) (A *ᵥ x) = {x} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => inj x hx z y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      (by simp [je]),by rintro rfl; exact mem_filter.mpr ⟨hx,rfl⟩⟩
  simp [pushed,eq]
end Mass
