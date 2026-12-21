import HalfTilt

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Bisection
variable {n r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r}
  {t : Vec n} {a : Param n}

def totals (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  fiber A (Icc (l+l) (u+u)) (b+b)

def half (h : SupportBox p l u) (t x : Vec n) :=
  if x ∈ splitSet l u t then joint p x * joint p (t-x) / joint h.doubled t else 0

def output (h : SupportBox p l u) (A : Mat r n) (t : Vec n) :=
  Info.push (splitSet l u t) (half h t) A.mulVec

variable (h : SupportBox p l u)
include h

theorem halfPos (ht : t ∈ totals A l u b) {x : Vec n} (hx : x ∈ splitSet l u t) :
    0 < half h t x := by
  rw [half,if_pos hx]
  exact div_pos (mul_pos (h.jointPos (splitMem.mp hx).1) (h.jointPos (splitMem.mp hx).2))
    (h.doubleBox.jointPos (mem_filter.mp ht).1)

theorem halfLaw (ht : t ∈ totals A l u b) : OnSet (splitSet l u t) (half h t) := by
  constructor
  · intro x
    by_cases hx : x ∈ splitSet l u t
    · exact (halfPos h ht hx).le
    simp [half,hx]
  · exact fun x hx => if_neg hx
  · have ht' := h.doubleBox.jointPos (mem_filter.mp ht).1
    rw [sum_congr rfl (f := half h t) (g := fun x => joint p x * joint p (t-x) / joint h.doubled t)
      (fun x hx => if_pos hx),← sum_div,← h.jointDouble,div_self ht'.ne']

theorem outEq (A : Mat r n) (t : Vec n) (y : Vec r) :
    output h A t y =
      (∑ x ∈ fiber A (splitSet l u t) y, joint p x * joint p (t-x)) / joint h.doubled t := by
  rw [sum_div]
  exact sum_congr rfl fun x hx => if_pos (mem_filter.mp hx).1

theorem central (tu : A.IsTotallyUnimodular) (ht : t ∈ totals A l u b) (y : Vec r) :
    output h A t y ≤ output h A t b := by
  rw [outEq,outEq]
  apply div_le_div_of_nonneg_right _ (nn _ _)
  have e := weightedCenter tu (l ⊔ (t-u)) t (pairWeight (fun i => (p i).p) t)
    b y (mem_filter.mp ht).2 (fun i => (h.site i).profile _)
  simp only [count,wt,pairWeight,prod_mul_distrib] at e
  exact e

theorem centralPos (tu : A.IsTotallyUnimodular) (ht : t ∈ totals A l u b) :
    0 < output h A t b := by
  have L := Info.pushLaw (halfLaw h ht) A.mulVec
  by_contra! z
  have zero (y) : output h A t y = 0 :=
    le_antisymm ((central h tu ht y).trans z) (L.nn y)
  exact zero_ne_one ((sum_eq_zero (fun y _ => zero y)).symm.trans L.norm)

theorem surprise (tu : A.IsTotallyUnimodular) (ht : t ∈ totals A l u b) :
    -log (output h A t b) ≤ Info.H (splitSet l u t) (half h t) A.mulVec := by
  let s := (splitSet l u t).image A.mulVec
  have L := Info.pushLaw (halfLaw h ht) A.mulVec
  calc
    _ = ∑ y ∈ s, output h A t y * -log (output h A t b) := by
      rw [← sum_mul]; exact (one_mul _).symm.trans (congrArg (· * _) L.norm.symm)
    _ ≤ ∑ y ∈ s, -(output h A t y) * log (output h A t y) := by
      apply sum_le_sum
      intro y _
      rcases (show 0 ≤ output h A t y from L.nn _).eq_or_lt with e|e
      · simp [← e]
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log e (central h tu ht y))) e.le
    _ = _ := rfl

theorem factor (t : Vec n) (a : Param n) :
    tilt h.doubled a t = joint h.doubled t * factor2 p a t := by
  rw [tilt,factor2,show means h.doubled = means p + means p from funext h.doubleMean]

theorem conditional (A : Mat r n) (b : Vec r) (a : Param n) (g : Vec n → Vec n → ℝ) :
    ∑ t ∈ totals A l u b, (∑ x ∈ splitSet l u t, g t x * half h t x) * tilt h.doubled a t =
    ∑ v ∈ halves A l u b, g (v.1+v.2) v.1 * W p a v := by
  rw [byTotals]
  apply sum_congr rfl
  intro t ht
  have ne := (h.doubleBox.jointPos (mem_filter.mp ht).1).ne'
  rw [sum_mul,factor]
  apply sum_congr rfl
  intro x hx
  simp only [W,add_sub_cancel,half,if_pos hx]
  field_simp

end Mass.Bisection
