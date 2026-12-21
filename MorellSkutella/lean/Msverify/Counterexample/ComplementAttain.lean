/- A routing attaining the complemented lower bound, including the n=3
control at the weak discrepancy threshold. -/
import Msverify.Counterexample.Complement

namespace Msverify.Complement

open Node BLRT.Kind

variable {k : ℕ}

/-- Both outer destinations use their short arcs. All middle destinations
use the true side. Central destination j takes the false side of copy j+1. -/
private def witness : Routing tail head (source (k := k)) sink
  | .inl (i,b) => by
    refine ⟨[side i b start, side i b short], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [side, tail, head, outer]
  | .inr (.inl i) => by
    refine ⟨[side i true start, side i true stem, side i true cross, side i true middle],
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, tail, head, mid]
  | .inr (.inr j) => by
    refine ⟨[side j.succ false start, side j.succ false stem, side j.succ false visit, last j],
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, last, tail, head, center]

theorem attain (hk : 2 ≤ k) :
    ∃ r : Routing tail head (source (k := k)) sink,
      ∀ a, |routingLoad tail head demand r a - x a| ≤ gap k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hz : ∀ i : Fin k, (0 : Fin (k+1)) ≠ i.succ := fun i => (Fin.succ_pos i).ne
  refine ⟨witness, ?_⟩
  rintro (⟨i,b,e⟩|j)
  · cases b <;> cases e <;> cases i using Fin.cases <;>
      simp [routingLoad, Fintype.sum_sum_type, Fintype.sum_prod_type, hz,
        demand, witness, DirectedPath.flow, arcListFlow, side, last, x, mul_ite,
        abs_le, D, M, gap] <;> (try constructor) <;> linarith
  · simp [routingLoad, Fintype.sum_sum_type, demand, witness,
      DirectedPath.flow, arcListFlow, side, last, x, mul_ite, gap]; linarith

open C1

theorem exact_error {k : ℕ} (hk : 2 ≤ k) :
    (∀ p : Routing tail head source (sink ∘ labels k),
      ∃ a, gap k ≤ |routingLoad tail head (demand ∘ labels k) p a - x a|) ∧
    (∃ p : Routing tail head source (sink ∘ labels k),
      ∀ a, |routingLoad tail head (demand ∘ labels k) p a - x a| ≤ gap k) := by
  refine ⟨discrepancy hk,?_⟩
  obtain ⟨r,hr⟩ := attain hk
  refine ⟨fun i => r (labels k i),fun a => ?_⟩
  have he : routingLoad tail head (demand ∘ labels k) (terminal := sink ∘ labels k)
      (fun i => r (labels k i)) a = routingLoad tail head demand r a :=
    Equiv.sum_comp (labels k) (fun j => demand j * ((r j).flow a : ℝ))
  rw [he]
  exact hr a

theorem equality_control :
    Good tail head source (sink ∘ labels 2) (demand ∘ labels 2) x := by
  obtain ⟨p,h⟩ := (exact_error (k := 2) le_rfl).2
  refine ⟨p,fun a => ?_⟩
  rw [maximum le_rfl]
  have e : gap 2 = D 2 := by norm_num [gap,D]
  have ha := h a
  rw [e,abs_le] at ha
  constructor <;> linarith [ha.1,ha.2]

end Msverify.Complement
