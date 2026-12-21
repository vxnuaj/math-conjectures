import BlockStep
noncomputable section
open Finset Real
namespace Mass.Block
open Info
namespace Frame
variable {α β γ η I J : Type} [DecidableEq β] [DecidableEq η] [Fintype I]
  {F : Frame α β γ η I J} {p : α → ℝ} {q : γ → ℝ} {j : J} {i : I}
  {T : Finset ℝ} {u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

variable [Fintype J] {L : ℝ}

/-- A single conditional entropy penalty at the fully resolved leaves
suffices after mixing all blocks. -/
theorem blocks (hf : F.fine) (hc : F.closed) (hp : F.ok p)
    (dec : ∀ r, F.ok r → (∀ j, F.full r j) → fixed r F.f id)
    (leaf : ∀ r, F.ok r → (∀ j, F.full r j) →
      ∃ z, F.Safe r z ∧ (∑ j, F.charge z j) ≤ F.score z + L) :
    ∃ q, F.Safe p q ∧ cond F.B p F.f - L ≤ F.score q := by
  classical
  have aux (A : Finset J) (r) (hr : F.ok r) (d : F.done r Aᶜ) :
      ∃ q, F.Safe r q ∧ cond F.B r F.f + F.bank q Aᶜ ≤ F.score q + L := by
    induction A using Finset.induction_on generalizing r with
    | empty =>
      have fullR : ∀ j, F.full r j := fun j => d j (by simp)
      obtain ⟨z,hz,e⟩ := leaf r hr fullR
      exact ⟨z,hz,by simpa [bank,defined hr.law (dec r hr fullR)] using e⟩
    | @insert j A no ih =>
      have eq : insert j (insert j A)ᶜ = Aᶜ := by
        ext y
        by_cases e : y = j
        · subst y; simp [no]
        simp [e]
      apply runColumn (j := j) hf hc hr d (by simp)
      rw [eq]
      exact ih
  obtain ⟨q,hq,b⟩ := aux univ p hp (by intro j hj; simp at hj)
  simp [bank] at b
  exact ⟨q,hq,by linarith only [b]⟩
end Frame
end Mass.Block
