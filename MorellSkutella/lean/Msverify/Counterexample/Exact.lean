/- The two bounds use exactly the same instance and terminal order. -/
import Msverify.Counterexample.Question
import Msverify.Counterexample.Attain

namespace Msverify.BLRT
open Node C1

theorem exact_error {k : ℕ} (hk : 3 ≤ k) :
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
    Good tail head source (sink ∘ labels 3) (demand ∘ labels 3) x := by
  obtain ⟨p,h⟩ := (exact_error (k := 3) le_rfl).2
  refine ⟨p,fun a => ?_⟩
  rw [maximum le_rfl]
  have e : gap 3 = D 3 := by norm_num [gap,D]
  have ha := h a
  rw [e,abs_le] at ha
  constructor <;> linarith [ha.1,ha.2]

end Msverify.BLRT
