import LawMaps
noncomputable section
open Finset
namespace Mass.Info
variable {α β γ : Type} [DecidableEq β] [DecidableEq γ]
  {A : Finset α} {p : α → ℝ} {r : α → γ → ℝ} {C : Finset γ} {Y : α → β} {U : Finset (β × γ)}

def joinLaw (A : Finset α) (p : α → ℝ) (Y : α → β) (C : Finset γ) (r : α → γ → ℝ) :=
  mix A p (fun x => push C (r x) (Prod.mk (Y x)))

structure Joins (A : Finset α) (p : α → ℝ) (Y : α → β)
    (C : Finset γ) (r : α → γ → ℝ) (U : Finset (β × γ)) : Prop where
  law : OnSet A p
  each : ∀ x ∈ A, p x ≠ 0 → OnSet C (r x)
  sub : ∀ x ∈ A, p x ≠ 0 → ∀ y ∈ C, r x y ≠ 0 → (Y x,y) ∈ U

theorem Joins.piece (h : Joins A p Y C r U) {z} (nz : joinLaw A p Y C r z ≠ 0) :
    ∃ x ∈ A, p x ≠ 0 ∧ ∃ y ∈ C, r x y ≠ 0 ∧ (Y x,y) = z := by
  obtain ⟨x,hx,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  have n1 := left_ne_zero_of_mul n
  have n2 := right_ne_zero_of_mul n
  obtain ⟨y,hy,pos,e⟩ := pushPiece (h.each _ hx n1)
    (((pushLaw (h.each _ hx n1) (Prod.mk (Y x))).nn z).lt_of_ne n2.symm)
  exact ⟨x,hx,n1,y,hy,pos.ne',e⟩

theorem Joins.sum (h : Joins A p Y C r U) (g : β × γ → ℝ) :
    ∑ z ∈ U, g z * joinLaw A p Y C r z = ∑ x ∈ A, p x * ∑ y ∈ C, g (Y x,y) * r x y := by
  rw [joinLaw,mix_expect]
  refine sum_congr rfl fun x hx => ?_
  by_cases n : p x = 0
  · simp [n]
  have eq := sumLaw (h.each x hx n) (pushOn (h.each _ hx n) (f := Prod.mk (Y x)) (h.sub x hx n))
    rfl g
  refine congrArg (p x * ·) ?_
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (eq.trans (sum_congr rfl fun _ _ => mul_comm _ _))

theorem Joins.result (h : Joins A p Y C r U) : OnSet U (joinLaw A p Y C r) := by
  refine ⟨fun z => sum_nonneg fun x hx => ?_,fun z hz => ?_,?_⟩
  · by_cases n : p x = 0
    · simp [n]
    exact mul_nonneg (h.law.nn x) ((pushLaw (h.each x hx n) _).nn z)
  · by_contra n
    obtain ⟨x,hx,nx,y,hy,ny,rfl⟩ := h.piece n
    exact hz (h.sub x hx nx y hy ny)
  have e := h.sum (fun _ => 1)
  simp only [one_mul] at e
  rw [e,← h.law.norm]
  refine sum_congr rfl fun x hx => ?_
  by_cases n : p x = 0
  · simp [n]
  rw [(h.each x hx n).norm,mul_one]

theorem Joins.first (h : Joins A p Y C r U) : push U (joinLaw A p Y C r) Prod.fst = push A p Y := by
  apply pushTest
  intro g
  have eq := h.sum (g ∘ Prod.fst)
  simp only [Function.comp_apply,← mul_sum] at eq
  refine (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (eq.trans ?_)
  refine sum_congr rfl fun x hx => ?_
  by_cases n : p x = 0
  · simp [n]
  rw [(h.each x hx n).norm,mul_one]
end Mass.Info
