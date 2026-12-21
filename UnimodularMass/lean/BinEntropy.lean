import InfoGain
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- Sum differences over the accumulated masses of earlier atoms. -/
theorem sumBefore (S : Finset α) (w : α → ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ S, (g ((∑ j ∈ S.filter (· < i), w j) + w i) -
      g (∑ j ∈ S.filter (· < i), w j))) = g (∑ i ∈ S, w i) - g 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S gt ih =>
    have no : a ∉ S := fun h => lt_irrefl _ (gt a h)
    have e : S.filter (· < a) = S := filter_true_of_mem gt
    rw [sum_insert no,sum_insert no,filter_insert,if_neg (lt_irrefl _),e]
    have eq (i) (hi : i ∈ S) : (insert a S).filter (· < i) = S.filter (· < i) := by
      rw [filter_insert,if_neg (not_lt.mpr (gt i hi).le)]
    rw [sum_congr (s₁ := S) (f := fun i => g ((∑ j ∈ (insert a S).filter (· < i), w j) + w i) -
      g (∑ j ∈ (insert a S).filter (· < i), w j)) rfl (fun i hi => by rw [eq i hi] : ∀ i ∈ S, _ =
      g ((∑ j ∈ S.filter (· < i), w j) + w i) - g (∑ j ∈ S.filter (· < i), w j)),ih]
    rw [add_comm (w a)]
    ring

theorem sumAfter (S : Finset α) (w : α → ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ S, (g (∑ j ∈ S.filter (i < ·), w j) -
      g ((∑ j ∈ S.filter (i < ·), w j) + w i))) = g 0 - g (∑ i ∈ S, w i) := by
  have t := sumBefore (α := OrderDual α) S w g
  rw [← neg_inj,← sum_neg_distrib]
  simp only [neg_sub]
  exact t

def step (a t : ℝ) := negMulLog (t+a) - negMulLog t

theorem stepDecrease {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    step a (t+b) ≤ step a t := by
  by_cases e : a+b = 0
  · rw [show b = 0 by linarith,add_zero]
  have p : 0 < a+b := (add_nonneg ha hb).lt_of_ne (Ne.symm e)
  let u := a/(a+b)
  let v := b/(a+b)
  have un : 0 ≤ u := div_nonneg ha p.le
  have vn : 0 ≤ v := div_nonneg hb p.le
  have tot : u+v = 1 := by rw [← div_self p.ne',add_div]
  have mix : u*t+v*(t+b+a) = t+b := by unfold u v; field_simp; ring
  have rev : v*t+u*(t+b+a) = t+a := by unfold u v; field_simp; ring
  have ht' : t+b+a ∈ Set.Ici (0:ℝ) := add_nonneg (add_nonneg ht hb) ha
  have h := concaveOn_negMulLog.2 (show t ∈ Set.Ici (0:ℝ) from ht) ht' un vn tot
  have k := concaveOn_negMulLog.2 (show t ∈ Set.Ici (0:ℝ) from ht) ht' vn un
    ((add_comm v u).trans tot)
  simp only [smul_eq_mul,mix,rev] at h k
  have eq (x : ℝ) : u*x + v*x = x := by rw [← add_mul,tot,one_mul]
  unfold step
  linarith only [h,k,eq (negMulLog t),eq (negMulLog (t+b+a))]

def beforeBin (S : Finset α) (f : α → β) (i : α) :=
  (S.filter (· < i)).filter fun j => f j = f i

theorem binSum (S : Finset α) (w : α → ℝ) (f : α → β) :
    H S w f = ∑ i ∈ S, step (w i) (∑ j ∈ beforeBin S f i, w j) := by
  unfold H Hfin
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
    (fun i hi => mem_image_of_mem _ hi) (fun i => step (w i) (∑ j ∈ beforeBin S f i, w j))]
  apply sum_congr rfl
  intro y _
  have t := sumBefore (S.filter (fun j => f j = y)) w negMulLog
  rw [negMulLog_zero,sub_zero] at t
  change negMulLog _ = _
  unfold push
  rw [← t]
  apply sum_congr rfl
  intro i hi
  have e : beforeBin S f i = (S.filter (fun j => f j = y)).filter (· < i) := by
    simp only [beforeBin,filter_filter,(mem_filter.mp hi).2,and_comm]
  rw [e]
  rfl

def charge (S : Finset α) (w : α → ℝ) (j i : α) :=
  let t := ∑ k ∈ (S.filter (· < i)).filter (j < ·), w k
  step (w i) t - step (w i) (t+w j)

theorem chargeNN {S : Finset α} {w : α → ℝ} (hw : OnSet S w) (j i : α) :
    0 ≤ charge S w j i :=
  sub_nonneg.mpr (stepDecrease (sum_nonneg fun k _ => hw.nn k) (hw.nn i) (hw.nn j))

theorem binLoss {S : Finset α} (w : α → ℝ) {f : α → β} (hf : MonotoneOn f S) :
    Hfin S w - H S w f =
      ∑ i ∈ S, ∑ j ∈ S.filter (· < i), (if f j = f i then charge S w j i else 0) := by
  rw [binSum,Hfin,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have e : step (w i) 0 = -w i * log (w i) := by simp [step,negMulLog]
  rw [← e,← sumAfter (beforeBin S f i) w (step (w i))]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h,eq⟩ := mem_filter.mp hj
  have d : (beforeBin S f i).filter (j < ·) = (S.filter (· < i)).filter (j < ·) := by
    ext k
    simp only [beforeBin,mem_filter]
    refine ⟨fun e => ⟨e.1.1,e.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    exact le_antisymm (hf t.1.1 hi t.1.2.le)
      (eq.ge.trans (hf (mem_filter.mp h).1 t.1.1 t.2.le))
  rw [d]
  rfl
end Mass.Info
