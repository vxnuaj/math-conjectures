import OpenTargets
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β γ ι : Type} [DecidableEq β] [DecidableEq γ]
    {B : Finset α} {p q : α → ℝ} {T : Finset ι} {w : ι → ℝ}

/-- Pushforward of masses on a finite domain, zero outside the image. -/
def push (B : Finset α) (p : α → ℝ) (f : α → β) (y : β) : ℝ :=
  ∑ x ∈ B.filter (fun x => f x = y), p x

def H (B : Finset α) (p : α → ℝ) (f : α → β) : ℝ :=
  Hfin (B.image f) (push B p f)

def mix (T : Finset ι) (w : ι → ℝ) (p : ι → α → ℝ) (x : α) : ℝ :=
  ∑ i ∈ T, w i * p i x

theorem expect (B : Finset α) (p : α → ℝ) (f : α → β) (g : β → ℝ) :
    ∑ y ∈ B.image f, push B p f y * g y = ∑ x ∈ B, p x * g (f x) := by
  rw [← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
    (fun x hx => mem_image_of_mem _ hx) (fun x => p x * g (f x))]
  apply sum_congr rfl
  intro y _
  rw [push,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem pushOff (B : Finset α) (p : α → ℝ) (f : α → β) (y : β) (hy : y ∉ B.image f) :
    push B p f y = 0 := by
  refine sum_eq_zero fun x hx => False.elim (hy ?_)
  exact mem_image.mpr ⟨x,mem_filter.mp hx⟩

theorem pushNorm (B : Finset α) (p : α → ℝ) (f : α → β) :
    ∑ y ∈ B.image f, push B p f y = ∑ x ∈ B, p x := by
  simpa only [mul_one] using expect B p f (fun _ => 1)

theorem pushLaw (hp : OnSet B p) (f : α → β) : OnSet (B.image f) (push B p f) :=
  ⟨fun _ => sum_nonneg fun x _ => hp.nn x,pushOff B p f,(pushNorm _ _ _).trans hp.norm⟩

theorem lePush (hp : OnSet B p) (f : α → β) {x : α} (hx : x ∈ B) :
    p x ≤ push B p f (f x) :=
  single_le_sum (fun y _ => hp.nn y) (mem_filter.mpr ⟨hx,rfl⟩)

theorem pushPiece {f : α → β} {y : β} (hp : OnSet B p) (h : 0 < push B p f y) :
    ∃ x ∈ B, 0 < p x ∧ f x = y := by
  by_contra! bad
  apply h.ne'
  exact sum_eq_zero fun x hx => le_antisymm
    (le_of_not_gt fun pos => bad x (mem_filter.mp hx).1 pos (mem_filter.mp hx).2) (hp.nn x)

theorem pushComp (B : Finset α) (p : α → ℝ) (f : α → β) (g : β → γ) :
    push (B.image f) (push B p f) g = push B p (g ∘ f) := by
  funext y
  simpa only [push,sum_filter,Function.comp_apply,mul_ite,mul_one,mul_zero] using
    expect B p f (fun z => if g z = y then 1 else 0)

theorem entAsSum (B : Finset α) (p : α → ℝ) (f : α → β) :
    H B p f = ∑ x ∈ B, -p x * log (push B p f (f x)) := by
  simp only [H,Hfin,neg_mul,sum_neg_distrib]
  rw [expect B p f (fun y => log (push B p f y))]

theorem entSub (hp : OnSet B p) (f : α → β) : H B p f ≤ Hfin B p := by
  rw [entAsSum,Hfin]
  apply sum_le_sum
  intro x hx
  rcases (hp.nn x).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonpos_left (log_le_log e (lePush hp f hx)) (neg_nonpos.mpr e.le)

theorem hfinNonneg (hp : OnSet B p) : 0 ≤ Hfin B p :=
  sum_nonneg fun x hx => negMulLog_nonneg (hp.nn x)
    ((single_le_sum (fun y _ => hp.nn y) hx).trans hp.norm.le)

theorem entOn {A : Finset α} (h : ∀ x ∉ A, p x = 0) (h' : ∀ x ∉ B, p x = 0) :
    Hfin A p = Hfin B p := by
  classical
  let U := A ∪ B
  have eq (S : Finset α) (s : S ⊆ U) (z : ∀ x ∉ S, p x = 0) : Hfin S p = Hfin U p :=
    sum_subset s fun x _ hx => by simp [z _ hx]
  exact (eq _ subset_union_left h).trans (eq _ subset_union_right h').symm

theorem entSame {f : α → β} {g : ι → β} (e : push B p f = push T w g) :
    H B p f = H T w g := by
  unfold H
  rw [e]
  exact entOn (by rw [← e]; exact pushOff _ _ _) (pushOff _ _ _)

theorem entEqOfPartition {f : α → β} {g : α → γ} (_hp : OnSet B p)
    (e : ∀ x ∈ B, p x ≠ 0 → ∀ y ∈ B, p y ≠ 0 → (f x = f y ↔ g x = g y)) :
    H B p f = H B p g := by
  rw [entAsSum,entAsSum]
  apply sum_congr rfl
  intro x hx
  by_cases z : p x = 0
  · simp [z]
  have t : push B p f (f x) = push B p g (g x) := by
    rw [push,push,sum_filter,sum_filter]
    apply sum_congr rfl
    intro y hy
    by_cases h : p y = 0
    · simp [h]
    simp only [e y hy h x hx z]
  rw [t]

theorem mix_sum (B : Finset α) (T : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) :
    ∑ x ∈ B, mix T w v x = ∑ t ∈ T, w t * ∑ x ∈ B, v t x := by
  simp only [mix,mul_sum]
  rw [sum_comm]

theorem mix_expect (B : Finset α) (T : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) (g : α → ℝ) :
    ∑ x ∈ B, g x * mix T w v x = ∑ t ∈ T, w t * ∑ x ∈ B, g x * v t x := by
  simp only [mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem mix_push (B : Finset α) (T : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) (f : α → β) :
    push B (mix T w v) f = mix T w (fun t => push B (v t) f) := by
  funext y
  exact mix_sum _ _ _ _

theorem mixLaw {v : ι → α → ℝ} (hw : OnSet T w) (hv : ∀ i ∈ T, OnSet B (v i)) :
    OnSet B (mix T w v) := by
  refine ⟨fun x => sum_nonneg (fun i hi => mul_nonneg (hw.nn _) ((hv _ hi).nn _)),
    fun x hx => sum_eq_zero fun i hi => by rw [(hv _ hi).off _ hx,mul_zero],?_⟩
  rw [mix_sum]
  exact (sum_congr rfl fun i hi => by rw [(hv _ hi).norm,mul_one]).trans hw.norm

theorem mixPos {v : ι → α → ℝ} (hw : OnSet T w) (hv : ∀ i ∈ T, OnSet B (v i))
    {i : ι} (hi : i ∈ T) (wi : 0 < w i) {x : α} (hx : 0 < v i x) : 0 < mix T w v x :=
  (mul_pos wi hx).trans_le (single_le_sum
    (fun j hj => mul_nonneg (hw.nn j) ((hv j hj).nn x)) hi)

theorem entropyConcave {v : ι → α → ℝ} (hw : OnSet T w) (hv : ∀ i ∈ T, OnSet B (v i)) :
    ∑ i ∈ T, w i * Hfin B (v i) ≤ Hfin B (mix T w v) := by
  simp only [Hfin,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun x _ => concaveOn_negMulLog.le_map_sum
    (fun i _ => hw.nn i) hw.norm (p := fun i => v i x) (fun i hi => (hv i hi).nn x)

end Mass.Info
