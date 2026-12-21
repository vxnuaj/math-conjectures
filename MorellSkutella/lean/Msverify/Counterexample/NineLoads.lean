/- Local consequences of unsplittability. -/
import Msverify.Counterexample.NineGraph

namespace Msverify.Nine

open Node Case Letter Link Pair Spur Joint Elbow

set_option maxHeartbeats 1500000 in
theorem balanced (r : Case) : FractionalMultiflow (tail (r:=r)) head source sink demand x := by
  refine ⟨fun e => (positive e).le,fun w => ?_⟩
  rw [divergence]
  have ht (j : Index r) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases w with _|⟨i,j⟩|⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩|z)
  · simp only [incidence,multiflowBalance,realEndpointBalance,Index,Fintype.sum_sum_type,
      Fintype.sum_prod_type,letter_sum,pair_sum]
    simp
    cases r <;> norm_num [demand,x,low,high,count,extra,longMass,shortMass,Fintype.card_fin]
  all_goals try rw [ht]
  all_goals try simp [multiflowBalance,realEndpointBalance]
  all_goals try cases j
  all_goals cases r
  all_goals try exact Fin.elim0 i
  all_goals norm_num [incidence,x,demand,low,high,
    count,extra,longMass,shortMass,Fintype.card_fin]

abbrev Routes (r : Case) := Routing (tail (r:=r)) head source sink
variable {r : Case} (p : Routes r)

noncomputable def load := routingLoad tail head demand p

def Below : Prop := ∀ a, |load p a - x a| < high r + 1

theorem law (v : Node r) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem sink_load (j : Index r) : incidence (load p) (sink j) = -demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

theorem params (r : Case) : 0 < low r ∧ low r ≤ high r ∧ 2*high r < 3*low r := by
  cases r <;> norm_num [low,high]

def Possible (r : Case) (v : ℝ) :=
  v = 0 ∨ (low r ≤ v ∧ v ≤ high r) ∨ 2 * low r ≤ v

theorem possible (a : Arc r) : Possible r (load p a) := by
  unfold load routingLoad
  have hp := params r
  apply Finset.sum_induction _ (Possible r)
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
  · exact Or.inr (Or.inl (by simpa [h] using bounds i))

theorem quantum (a : Arc r) : load p a = 0 ∨ low r ≤ load p a := by
  rcases possible p a with h|h|h
  · exact Or.inl h
  · exact Or.inr h.1
  · exact Or.inr (by linarith [params r])

theorem nonnegative (a : Arc r) : 0 ≤ load p a := by
  rcases quantum p a with h|h <;> linarith [params r]

theorem binary {a b : Arc r} {s : ℝ} (hs : load p a + load p b = s)
    (hn : s ≤ high r) : load p a = 0 ∨ load p a = s := by
  rcases quantum p a with h|h
  · exact Or.inl h
  rcases quantum p b with h'|h'
  · exact Or.inr (by linarith)
  linarith [params r]

theorem double {a b : Arc r} (hs : load p a + load p b = 2*high r) :
    load p a = 0 ∨ load p a = high r ∨ load p a = 2*high r := by
  rcases possible p a with h|⟨h₁,h₂⟩|h
  · exact Or.inl h
  · rcases possible p b with g|⟨g₁,g₂⟩|g
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · linarith [params r]
  · rcases quantum p b with g|g
    · exact Or.inr (Or.inr (by linarith))
    · linarith [params r]

end Msverify.Nine
