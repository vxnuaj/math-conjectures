import Completion.Interpolation
import Compression

/-! Transfer and reconstruction bounds with the functions defined on the
    sampled bits themselves. -/

noncomputable section
open Finset Function
namespace Ferrers.Stab.Interpolation
open Compression

variable {I : Type} [DecidableEq I] [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem risk_reconstruct (P : Rel V) (i : I) (U : Finset (V i)) (q : Dist (V i))
    (hu : ∀ b ∈ U, 0 < q.p b) (M : ℕ) (hq : ∀ a, 0 < q.p a → 1 ≤ (M:ℝ) * q.p a)
    (f : V i → (U → Prop) → Prop) (hf : ∀ a, Monotone (f a)) :
    risk w (reconstruct i U f (restrict i U P)) ≤ (M:ℝ)^2 * risk (update w i q) P := by
  obtain ⟨hm,hs⟩ := inflate_uses i U hf
  rw [reconstruct_restrict]
  exact risk_extend w P i q M hq _ hm fun a u v h => hs a u v fun b hb => h b (hu b hb)

/-- A single set of at most M labels supplies all the bits of every input. -/
theorem upper (hd : 2 ≤ Fintype.card I) (P : Rel V) (hp : Ample univ P)
    (i : I) (M : ℕ) (hm : 0 < M) :
    ∃ (U : Finset (V i)) (f : V i → (U → Prop) → Prop),
      U.card ≤ M ∧ (∀ a, Monotone (f a)) ∧
      Ample univ (reconstruct i U f (restrict i U P)) ∧
      distEdit w P (reconstruct i U f (restrict i U P)) ≤
        3 * ((Fintype.card I:ℝ) + 1) / (M:ℝ)^(1 / ((Fintype.card I:ℝ)-1)) := by
  obtain ⟨U,F,hU,hF,ha,he⟩ := compress w hd P hp i M hm
  obtain ⟨f,⟨hf,rfl⟩,_⟩ := (uses_iff i U F).mp hF
  refine ⟨U,f,hU,hf,ha,he.trans_eq ?_⟩
  ring

/-- The same example defeats all sampled sets and all monotone functions
    on their bits, even if the functions are chosen after seeing the array. -/
theorem lower (d : ℕ) (hd : 2 ≤ d) (a C : ℝ)
    (ha : 1 / ((d:ℝ)-1) < a) (hC : 0 < C) (M₀ : ℕ) :
    ∃ M n : ℕ, M₀ < M ∧ ∃ hn : 0 < n,
      Fintype.card (Axis (d-2)) = d ∧
      ∃ P : Rel (Shape (d-2) n), Ample univ P ∧
      ∀ (U : Finset (Label (d-2) n)) (f : Label (d-2) n → (U → Prop) → Prop),
        U.card ≤ M → (∀ b, Monotone (f b)) →
        C/(M:ℝ)^a < distEdit (Compression.uniform (d-2) hn) P
          (reconstruct none U f (restrict none U P)) := by
  obtain ⟨M,n,hM,hn,hd',P,hp,h⟩ := sharp d hd a C ha hC M₀
  refine ⟨M,n,hM,hn,hd',P,hp,?_⟩
  intro U f hu hf
  exact h U _ hu (inflate_uses (V := Shape (d-2) n) none U hf)

end Ferrers.Stab.Interpolation
