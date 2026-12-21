import SiteExtension
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ}
    {S : Finset β} {m : β → ℝ} {f : α → β} {W : α → ℝ}

theorem lawMember (hp : OnSet B p) : B.Nonempty := by
  by_contra! h
  have := hp.norm
  simp [h] at this

theorem transferSum (hp : OnSet B p) (h : ∀ x ∉ S, push B p f x = 0) (g : β → ℝ) :
    ∑ y ∈ S, push B p f y * g y = ∑ x ∈ B, p x * g (f x) := by
  rw [← expect B p f g]
  let t : ℝ := ∑' y, push B p f y * g y
  have e : t = ∑ y ∈ S, push B p f y * g y := tsum_eq_sum
    (fun y hy => by rw [h _ hy,zero_mul])
  exact e.symm.trans
      (tsum_eq_sum (f := fun y => push B p f y * g y) (s := B.image f) (fun y hy => by rw [(pushLaw hp f).off y hy,zero_mul]))

theorem sumLaw (hp : OnSet B p) (hm : OnSet S m) (he : push B p f = m) (g : β → ℝ) :
    ∑ y ∈ S, m y * g y = ∑ x ∈ B, p x * g (f x) := by
  subst m
  exact transferSum hp hm.off _

theorem variational (hp : OnSet B p) (hw : ∀ x ∈ B, 0 < W x) :
    Hfin B p + ∑ x ∈ B, log (W x) * p x ≤ log (∑ x ∈ B, W x) := by
  have h := logSum B p W (fun x _ => hp.nn x) (fun x hx => (hw x hx).le) (fun x hx _ => hw x hx)
  rw [hp.norm,log_one,one_mul,zero_sub,divg] at h
  rw [Hfin,← sum_add_distrib]
  exact (sum_le_sum (g := fun x => -(p x * (log (p x) - log (W x))))
    fun _ _ => le_of_eq (by ring)).trans (by rw [sum_neg_distrib]; exact neg_le.mp h)

theorem condBound (hp : OnSet B p) (hm : OnSet S m) (he : push B p f = m)
    (hw : ∀ x ∈ B, 0 < W x) :
    Hfin B p - H B p f + ∑ x ∈ B, log (W x) * p x ≤
      ∑ y ∈ S, m y * log (push B W f y) := by
  subst m
  have bound : divg (B.image f) (push B p f) (push B W f) ≤ divg B p W := by
    rw [divg,divg,← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
      (fun x hx => mem_image_of_mem _ hx) (fun x => p x * (log (p x)-log (W x)))]
    exact sum_le_sum fun y _ => logSum (B.filter (fun x => f x = y)) p W
      (fun x _ => hp.nn _) (fun x hx => (hw _ (mem_filter.mp hx).1).le)
      (fun x hx _ => hw _ (mem_filter.mp hx).1)
  rw [transferSum hp hm.off (fun y => log (push B W f y)),
    ← expect B p f (fun y => log (push B W f y))]
  simp only [H,Hfin,neg_mul,sum_neg_distrib]
  simp only [divg,mul_sub,sum_sub_distrib] at bound
  rw [sum_congr rfl (fun x (_ : x ∈ B) => mul_comm (log (W x)) (p x))]
  linarith

/-- Disintegrate a fixed demand law using the Gibbs weights, allowing zero demand masses. -/
theorem condGibbs (hm : OnSet S m) (sub : S ⊆ B.image f)
    (hw : ∀ x ∈ B, 0 < W x) :
    ∃ p, OnSet B p ∧ push B p f = m ∧
      Hfin B p - H B p f + ∑ x ∈ B, log (W x) * p x =
      ∑ y ∈ S, m y * log (push B W f y) := by
  classical
  let Z := push B W f
  have pos (x) (hx : x ∈ B) : 0 < Z (f x) :=
    sum_pos (fun i hi => hw i (mem_filter.mp hi).1) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let p (x) := if x ∈ B then m (f x) * W x / Z (f x) else 0
  have good (x) (hx : x ∈ B) : p x = m (f x) * W x / Z (f x) := if_pos hx
  have he : push B p f = m := by
    funext y
    by_cases hy : y ∈ B.image f
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [push,sum_congr rfl (g := fun i => m (f x) * W i / Z (f x)) (fun i hi => by
        rw [good i (mem_filter.mp hi).1,(mem_filter.mp hi).2]),← sum_div,← mul_sum]
      exact mul_div_cancel_right₀ _ (pos x hx).ne'
    rw [pushOff _ _ _ y hy,hm.off _ (fun e => hy (sub e))]
  have hp : OnSet B p := by
    refine ⟨fun x => ?_,fun x hx => if_neg hx,?_⟩
    · unfold p; split
      next hx => exact div_nonneg (mul_nonneg (hm.nn _) (hw x hx).le) (pos x hx).le
      exact le_rfl
    rw [← pushNorm B p f,he,← sum_subset sub (fun y _ h => hm.off y h),hm.norm]
  refine ⟨p,hp,he,?_⟩
  rw [sumLaw hp hm he (fun y => log (Z y)),entAsSum,he,Hfin,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rcases (hm.nn (f x)).eq_or_lt with z|nz
  · simp [good x hx,← z]
  rw [good x hx,log_div (mul_pos nz (hw _ hx)).ne' (pos _ hx).ne',log_mul nz.ne' (hw _ hx).ne']
  ring

end Mass.Info
