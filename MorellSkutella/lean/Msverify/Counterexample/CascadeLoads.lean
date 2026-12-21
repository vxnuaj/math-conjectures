/- The two stages use the same elementary restrictions on totals. -/
import Msverify.Counterexample.CascadeGraph
import Msverify.Counterexample.Threshold

namespace Msverify.Cascade

open Node Label Front Edge Nine.Link Nine.Joint
open Nine (Link Joint)

set_option maxHeartbeats 2000000 in
theorem balanced : FractionalMultiflow tail head source sink demand x := by
  refine ⟨fun e => (positive e).le,fun w => ?_⟩
  rw [divergence]
  have ht (j) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases w with _|⟨i,j⟩|j|j
  all_goals try rw [ht]
  all_goals try simp [multiflowBalance,realEndpointBalance,label_sum]
  all_goals try cases i
  all_goals try cases j
  all_goals norm_num [incidence,x,demand,first,second]

abbrev Routes := Routing tail head source sink
variable (p : Routes)

noncomputable def load := routingLoad tail head demand p
def Below : Prop := ∀ a, |load p a - x a| < 67

theorem law (v : Node) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem sink_load (j : Label) : incidence (load p) (sink j) = -demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

def Possible (v : ℝ) := v = 0 ∨ (49 ≤ v ∧ v ≤ 66) ∨ 2*49 ≤ v

theorem possible (a : Arc) : Possible (load p a) := by
  unfold load routingLoad
  apply Finset.sum_induction _ (Possible)
  · rintro x y (h|⟨h₁,h₂⟩|h) hy
    · simpa [h] using hy
    · rcases hy with g|⟨g₁,g₂⟩|g
      · exact Or.inr (Or.inl (by rw [g,add_zero]; exact ⟨h₁,h₂⟩))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · right; right
      rcases hy with g|⟨g₁,g₂⟩|g <;> linarith
  · exact Or.inl rfl
  intro i _
  rcases (p i).flow_eq_zero_or_one a with h|h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simpa [h] using demand_bounds i))

theorem quantum (a : Arc) : load p a = 0 ∨ 49 ≤ load p a := by
  rcases possible p a with h|h|h
  · exact Or.inl h
  · exact Or.inr h.1
  · exact Or.inr (by linarith)

theorem nonnegative (a : Arc) : 0 ≤ load p a := by
  rcases quantum p a with h|h <;> linarith

theorem binary {a b : Arc} {s : ℝ} (hs : load p a + load p b = s)
    (hn : s ≤ 66) : load p a = 0 ∨ load p a = s := by
  rcases quantum p a with h|h
  · exact Or.inl h
  rcases quantum p b with h'|h'
  · exact Or.inr (by linarith)
  linarith

theorem double {a b : Arc} (hs : load p a + load p b = 2*66) :
    load p a = 0 ∨ load p a = 66 ∨ load p a = 2*66 := by
  rcases possible p a with h|⟨h₁,h₂⟩|h
  · exact Or.inl h
  · rcases possible p b with g|⟨g₁,g₂⟩|g
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · linarith
  · rcases quantum p b with g|g
    · exact Or.inr (Or.inr (by linarith))
    · linarith


/-- Even at the larger private size 54, a positive contribution below that
size cannot be split from 66 plus that size. -/
theorem gap {s x y : ℝ} (hx : Possible x) (hy : Possible y) (hs : s ≤ 54)
    (sum : x+y = 66+s) (hh : x < s) : x = 0 := by
  rcases hx with hz|hx|hx
  · exact hz
  all_goals rcases hy with hy|hy|hy <;> linarith

end Msverify.Cascade
