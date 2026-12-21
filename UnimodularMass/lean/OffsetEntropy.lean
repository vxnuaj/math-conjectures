import Offset

noncomputable section
open Finset Real
namespace Mass.Info
variable {α ι : Type} [LinearOrder α]
    {T : Finset α} {u : α → ℝ} {A : Finset ι} {w : ι → ℝ} {k : ι → α → ℤ}
    {S : Finset ℝ} {p : ℝ → ℝ}

theorem hitBound (hw : OnSet A w) (f g : ι → ℤ) (le : ∀ a ∈ A, f a ≤ g a) :
    max (1 + (∑ a ∈ A, w a * (f a:ℝ)) - ∑ a ∈ A, w a*(g a:ℝ)) 0 ≤
    ∑ a ∈ A, w a * hit (f a) (g a) := by
  apply max_le
  · rw [← hw.norm,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro a ha
    have bound : 1 + (f a:ℝ) - g a ≤ hit (f a) (g a) := by
      unfold hit
      split
      · rename_i eq; rw [eq]; linarith
      have lt : f a + 1 ≤ g a := by have := le a ha; omega
      have e : (f a:ℝ) + 1 ≤ g a := by exact_mod_cast lt
      linarith
    linarith [mul_le_mul_of_nonneg_left bound (hw.nn a)]
  exact sum_nonneg fun a _ => mul_nonneg (hw.nn a) (by unfold hit; split <;> simp)

theorem lossSum (_hu : OnSet T u) (hw : OnSet A w) (mono : ∀ a ∈ A, MonotoneOn (k a) T) :
    Hfin T u - ∑ a ∈ A, w a * H T u (k a) =
    ∑ i ∈ T, ∑ j ∈ T.filter (· < i), (∑ a ∈ A, w a * hit (k a j) (k a i)) * charge T u j i := by
  have point (a) (ha : a ∈ A) : Hfin T u - H T u (k a) =
      ∑ i ∈ T, ∑ j ∈ T.filter (· < i), hit (k a j) (k a i) * charge T u j i := by
    rw [binLoss u (mono a ha)]
    simp [hit,ite_mul]
  have e : ∑ a ∈ A, w a * (Hfin T u - H T u (k a)) =
      Hfin T u - ∑ a ∈ A, w a * H T u (k a) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.norm,one_mul]
  rw [← e,sum_congr rfl (fun a ha => congrArg (w a * ·) (point a ha))]
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

def average (A : Finset ι) (w : ι → ℝ) (k : ι → α → ℤ) (i : α) :=
  ∑ a ∈ A, w a * (k a i:ℝ)

theorem avgMono (hw : OnSet A w) (h : ∀ a ∈ A, MonotoneOn (k a) T) :
    MonotoneOn (average A w k) T :=
  fun _ hx _ hy e => sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (h a ha hx hy e)) (hw.nn a)

/-- Common offset averaging of the barycenter along ordered atoms. The offset
law can be any finer common discretization with the required scalar means. -/
theorem offsetEntropy (hu : OnSet T u) (hw : OnSet A w)
    (h : ∀ a ∈ A, MonotoneOn (k a) T)
    (c : Cuts S p) (e : ∀ i ∈ T, ∑ s ∈ S, p s * (bump s (average A w k i):ℝ) = average A w k i) :
    ∑ a ∈ A, w a * H T u (k a) ≤
      ∑ s ∈ S, p s * H T u (fun i => bump s (average A w k i)) := by
  have m := avgMono hw h
  have g (s) (_ : s ∈ S) : MonotoneOn (fun i => bump s (average A w k i)) T :=
    fun _ hx _ hy le => bumpMono s (m hx hy le)
  rw [← sub_le_sub_iff_left (Hfin T u)]
  rw [lossSum hu c.law g,lossSum hu hw h]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  obtain ⟨hj,lt⟩ := mem_filter.mp hj
  apply mul_le_mul_of_nonneg_right _ (chargeNN hu j i)
  rw [collide c (m hj hi lt.le) (e _ hj) (e _ hi)]
  exact hitBound hw (fun a => k a j) (fun a => k a i) fun a ha => h _ ha hj hi lt.le

end Mass.Info
