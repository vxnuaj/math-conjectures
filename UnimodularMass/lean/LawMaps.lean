import CountsDual
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β γ ι : Type} [DecidableEq β] [DecidableEq γ] {A B : Finset α}
  {T : Finset ι} {p : α → ℝ} {q : ι → ℝ} {f : α → β} {g : ι → β}

theorem lawOn (hp : OnSet A p) (off : ∀ x ∉ B, p x = 0) : OnSet B p :=
  ⟨hp.nn,off,(show (∑' i, p i) = ∑ i ∈ B, p i from tsum_eq_sum off).symm.trans ((tsum_eq_sum hp.off).trans hp.norm)⟩

theorem pushOn (hp : OnSet A p) {C : Finset β} (h : ∀ x ∈ A, p x ≠ 0 → f x ∈ C) :
    OnSet C (push A p f) := by
  apply lawOn (pushLaw hp f)
  intro y hy
  exact sum_eq_zero fun x hx => by
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_contra n
    exact hy (e ▸ h x hx n)

theorem pushTest (h : ∀ φ : β → ℝ, ∑ x ∈ A, p x * φ (f x) = ∑ y ∈ T, q y * φ (g y)) :
    push A p f = push T q g := by
  funext z
  simpa only [push,sum_filter,mul_ite,mul_one,mul_zero] using h (fun y => if y = z then 1 else 0)

theorem pushCongr {g' : α → β} (e : ∀ x ∈ A, p x ≠ 0 → f x = g' x) :
    push A p f = push A p g' := by
  apply pushTest
  intro φ
  refine sum_congr rfl fun x hx => ?_
  by_cases n : p x = 0
  · simp [n]
  rw [e x hx n]

theorem pushSame (hp : OnSet A p) (e : push A p f = push T q g) (r : β → γ) :
    push A p (r ∘ f) = push T q (r ∘ g) := by
  apply pushTest
  intro φ
  have eq := transferSum hp (f := f) (S := T.image g) (by rw [e]; exact pushOff _ _ _) (φ ∘ r)
  rw [e,expect] at eq
  exact eq.symm

theorem pushVia (hp : OnSet A p) {C : Finset β} {w : β → ℝ}
    (hw : OnSet C w) (e : push A p f = w) (r : β → γ) :
    push A p (r ∘ f) = push C w r := by
  apply pushTest
  intro φ
  exact (sumLaw hp hw e (φ ∘ r)).symm

theorem entInjective (_hp : OnSet A p)
    (inj : ∀ x ∈ A, p x ≠ 0 → ∀ y ∈ A, p y ≠ 0 → f x = f y → x = y) :
    H A p f = Hfin A p := by
  rw [entAsSum,Hfin]
  apply sum_congr rfl
  intro x hx
  by_cases n : p x = 0
  · simp [n]
  have e : push A p f (f x) = p x := by
    refine sum_eq_single_of_mem x (mem_filter.mpr ⟨hx,rfl⟩) (fun y hy ne => ?_)
    by_contra z
    exact ne (inj y (mem_filter.mp hy).1 z x hx n (mem_filter.mp hy).2)
  rw [e]
end Mass.Info
