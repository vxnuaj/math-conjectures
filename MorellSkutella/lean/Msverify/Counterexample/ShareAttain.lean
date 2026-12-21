/- A matching routing on the graph with a shared middle destination. -/
import Msverify.Counterexample.Share

namespace Msverify.Share

open Node Kind

theorem label_succ (j : Fin 3) : label j.succ = j := by
  fin_cases j <;> rfl

def witness : Routing tail head source sink
  | .inl (i,false) => by
    refine ⟨[edge i left,edge i xa],?_,?_,?_,?_,?_,?_⟩ <;> simp [edge,tail,head,outer]
  | .inl (i,true) => by
    refine ⟨[edge i start,edge i link,edge i stem,edge i feed,edge i trunk,edge i yb],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [edge,tail,head,outer]
  | .inr (.inl j) => by
    refine ⟨[edge j.succ left,edge j.succ xt],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [edge,tail,head,mid,label_succ]
  | .inr (.inr j) => by
    refine ⟨[edge j.succ start,edge j.succ link,edge j.succ visit,last j],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [edge,tail,head,last,center]

set_option maxHeartbeats 2000000 in
theorem attain (a : Arc) : |load witness a - x a| ≤ 201 := by
  have hz : ∀ i : Fin 3, (0 : Fin 4) ≠ i.succ := fun i => (Fin.succ_pos i).ne
  rcases a with ⟨i,k⟩|j
  · cases k <;> cases i using Fin.cases <;>
      simp [load,routingLoad,Fintype.sum_sum_type,Fintype.sum_prod_type,hz,demand,witness,
        DirectedPath.flow,arcListFlow,edge,last,x,mul_ite,abs_le,split,label_succ,M]
    all_goals (try split_ifs) <;> norm_num [show label 0 = 0 by rfl]
  · simp [load,routingLoad,Fintype.sum_sum_type,Fintype.sum_prod_type,demand,witness,
      DirectedPath.flow,arcListFlow,edge,last,x,mul_ite]

theorem exact_error :
    (∀ p : Routing tail head source (sink ∘ labels),
      ∃ e, 201 ≤ |routingLoad tail head (demand ∘ labels) p e - x e|) ∧
    (∃ p : Routing tail head source (sink ∘ labels),
      ∀ e, |routingLoad tail head (demand ∘ labels) p e - x e| ≤ 201) := by
  refine ⟨discrepancy,fun i => witness (labels i),fun e => ?_⟩
  have he : routingLoad tail head (demand ∘ labels) (terminal := sink ∘ labels)
      (fun i => witness (labels i)) e = load witness e :=
    Equiv.sum_comp labels (fun j => demand j * ((witness j).flow e : ℝ))
  rw [he]
  exact attain e

end Msverify.Share
