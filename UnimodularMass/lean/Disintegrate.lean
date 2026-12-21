import ScalarRound

noncomputable section
open Finset Real
namespace Mass.Info
variable {α β γ : Type} [DecidableEq β] [DecidableEq γ] {B : Finset α} {p : α → ℝ}

def support (B : Finset α) (p : α → ℝ) (f : α → β) :=
  (B.image f).filter fun y => 0 < push B p f y

def given (B : Finset α) (p : α → ℝ) (f : α → β) (y : β) (x : α) :=
  if f x = y then p x / push B p f y else 0

theorem pushPos (hp : OnSet B p) (f : α → β) {x : α} (h : p x ≠ 0) :
    0 < push B p f (f x) :=
  ((hp.nn x).lt_of_ne h.symm).trans_le (lePush hp f (Classical.byContradiction fun n => h (hp.off x n)))

theorem inSupport (hp : OnSet B p) (f : α → β) {x : α} (h : p x ≠ 0) :
    f x ∈ support B p f :=
  mem_filter.mpr ⟨mem_image_of_mem _ (Classical.byContradiction fun n => h (hp.off x n)),
    pushPos hp f h⟩

theorem suppLaw (hp : OnSet B p) (f : α → β) : OnSet (support B p f) (push B p f) := by
  have off (y) (hy : y ∉ support B p f) : push B p f y = 0 := by
    by_contra e
    have t := ((pushLaw hp f).nn y).lt_of_ne (Ne.symm e)
    obtain ⟨x,hx,_,rfl⟩ := pushPiece hp t
    exact hy (mem_filter.mpr ⟨mem_image_of_mem _ hx,t⟩)
  exact ⟨(pushLaw hp f).nn,off,(sum_subset (filter_subset _ _)
    (fun y _ n => off y n)).trans (pushLaw hp f).norm⟩

theorem suppExp (hp : OnSet B p) (f : α → β) (g : β → ℝ) :
    ∑ y ∈ support B p f, push B p f y * g y = ∑ x ∈ B, p x * g (f x) :=
  (sum_subset (filter_subset _ _) (fun y _ n => by rw [(suppLaw hp f).off _ n,zero_mul])).trans
    (expect B p f g)

theorem givenLaw (hp : OnSet B p) {f : α → β} {y : β} (hy : y ∈ support B p f) :
    OnSet B (given B p f y) := by
  have t := (mem_filter.mp hy).2
  refine ⟨fun x => ?_,fun x hx => ?_,?_⟩
  · unfold given
    split
    · exact div_nonneg (hp.nn _) t.le
    exact le_rfl
  · simp [given,hp.off x hx]
  unfold given
  rw [← sum_filter,← sum_div]
  exact div_self t.ne'

theorem givenWeight (hp : OnSet B p) (f : α → β) (x : α) :
    push B p f (f x) * given B p f (f x) x = p x := by
  by_cases h : p x = 0
  · simp [given,h]
  rw [given,if_pos rfl,mul_div_cancel₀ _ (pushPos hp f h).ne']

theorem disintegrate (hp : OnSet B p) (f : α → β) (g : β → α → ℝ) :
    ∑ y ∈ support B p f, push B p f y * (∑ x ∈ B, given B p f y x * g y x) =
      ∑ x ∈ B, p x * g (f x) x := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  by_cases e : p x = 0
  · simp [given,e]
  rw [sum_eq_single_of_mem (f x) (inSupport hp f e),givenWeight hp f]
  intro y _ h
  simp [given,Ne.symm h]

theorem decompLaw (hp : OnSet B p) (f : α → β) :
    mix (support B p f) (push B p f) (given B p f) = p := by
  funext x
  by_cases h : p x = 0
  · simp [mix,given,h]
  rw [mix,sum_eq_single_of_mem (f x) (inSupport hp f h),givenWeight hp f]
  exact fun y _ ne => by simp [given,Ne.symm ne]

theorem hGiven (hp : OnSet B p) (f : α → β) :
    ∑ y ∈ support B p f, push B p f y * Hfin B (given B p f y) =
      Hfin B p - H B p f := by
  have t := disintegrate hp f (fun y x => -log (given B p f y x))
  simp only [mul_neg,sum_neg_distrib] at t
  rw [entAsSum,Hfin]
  simp only [Hfin,neg_mul,mul_neg,sum_neg_distrib]
  rw [t]
  simp only [← sum_neg_distrib]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x = 0
  · simp [h]
  rw [given,if_pos rfl,log_div h (pushPos hp f h).ne']
  ring

theorem expectationOfGiven (hp : OnSet B p) (f : α → β) (g : α → γ) (c : β → γ → ℝ) :
    ∑ a ∈ support B p f, push B p f a *
      (∑ j ∈ B.image g, push B (given B p f a) g j * c a j) =
      ∑ x ∈ B, p x * c (f x) (g x) := by
  simp_rw [expect]
  exact disintegrate hp f (fun a x => c a (g x))

theorem entropyOfGiven (hp : OnSet B p) (f : α → β) (g : α → γ) :
    ∑ a ∈ support B p f, push B p f a * H B (given B p f a) g =
      ∑ x ∈ B, p x * (-log (push B (given B p f (f x)) g (g x))) := by
  have t := disintegrate hp f (fun a x => -log (push B (given B p f a) g (g x)))
  simpa only [entAsSum,mul_neg,neg_mul] using t

end Mass.Info
