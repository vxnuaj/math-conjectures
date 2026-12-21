import DummyCounts
noncomputable section
open Finset Real
namespace Mass.Dummy
open Info
variable {J β : Type} [Fintype J] [Fintype β] [DecidableEq β]
    {p : J → β → ℝ} {S : J → Finset β}

variable [DecidableEq J] [Nonempty β]

omit [DecidableEq β] [DecidableEq J] in
theorem costBound (hp : ∀ j, OnSet (S j) (p j)) :
    Assignment.cost (Fintype.card β) (Fintype.card (Slots p)) ≤
      Assignment.cost (Fintype.card β) (Fintype.card J + Fintype.card β) := by
  unfold Assignment.cost
  rw [Fintype.card_sum,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : Fintype.card J = 0
  · have e : extra p = 0 := by
      haveI : IsEmpty J := Fintype.card_eq_zero_iff.mp h
      simp [extra,target,mass]
    rw [e,h,zero_add,zero_add,Nat.cast_zero,mul_zero,log_zero]
    apply log_nonneg
    have : 1 ≤ (Fintype.card β:ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  apply log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add_left (extraSmall hp).le _))
    (by norm_num)

theorem discard (hn : 0 < Fintype.card J) (hp : ∀ j, OnSet (S j) (p j)) :
    ∃ (A : Finset (J → β)) (q : (J → β) → ℝ), OnSet A q ∧
      (∀ j, push A q (fun x => x j) = p j) ∧
      Assignment.entropy S p -
        Assignment.cost (Fintype.card β) (Fintype.card J + Fintype.card β) ≤ Hfin A q ∧
      ∀ x ∈ A, dev p x ≤ 2*(extra p:ℝ) := by
  obtain ⟨w,hw,eq,e⟩ := withDummies hn hp
  let T := Assignment.exactSet (domain S p) oneHot (target p)
  let A := T.image (realPart p)
  let q := push T w (realPart p)
  refine ⟨A,q,pushLaw hw _,fun j => ?_,?_,?_⟩
  · unfold A q
    rw [pushComp]
    exact eq (.inl j)
  · have sub := subadd hw (realPart p) (fun i x => fakePart p x i) univ (by
      intro x _ _ y _ _ a b
      funext i
      cases i with
      | inl j => exact congrFun a j
      | inr j => exact b j (mem_univ j))
    have same (i : Fin (extra p)) :
        H T w (fun x => fakePart p x i) = Hfin univ (dummy p) := by
      change Hfin (T.image fun x => x (.inr i)) (push T w fun x => x (.inr i)) = _
      rw [show push T w (fun x => x (.inr i)) = dummy p from eq (.inr i)]
      exact entOn (by rw [← show push T w (fun x => x (.inr i)) = dummy p from eq (.inr i)]
                      exact pushOff _ _ _) (dummyLaw hp i).off
    have dec : Assignment.entropy (domain S p) (laws p) =
        Assignment.entropy S p + ∑ _ : Fin (extra p), Hfin univ (dummy p) :=
      Fintype.sum_sum_type _
    rw [dec] at e
    change Hfin T w ≤ Hfin A q + ∑ i, H T w (fun x => fakePart p x i) at sub
    simp_rw [same] at sub
    change _ ≤ Hfin T w at e
    linarith only [sub,e,costBound hp]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact deviations hp y (mem_filter.mp hy).2
end Mass.Dummy
