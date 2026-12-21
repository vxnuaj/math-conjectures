module
public import PlanarCover.Decorate
public import PlanarCover.Bands
/-! A root graph on at most k vertices can reserve one outgoing
edge per vertex. No orientation of the other edges is required. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] {d : Net V} {k : ℕ} {L : List V}

variable [Fintype V]

lemma plant_list (hk : 2 ≤ k) (r : ℕ) (p : V → V) (j : L.Nodup)
    (s : Safe d.G (stars p L) k)
    (room : d.live.card + L.length*tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (L.length*tips r) ∧ Safe e.G [] k ∧
      (Raised k d (stars p L) → Raised k e []) ∧
      ∀ f : V → ℚ, E d.G f + 2*(c r-1)*(∑ x ∈ L.toFinset, (f x-f (p x))^2) ≤ E e.G f := by
  induction L generalizing d with
  | nil =>
    simp only [List.length_nil,zero_mul]
    exact ⟨d,⟨Subset.rfl,by simp,fun _ _ => rfl⟩,s,id,by simp⟩
  | cons x l ih =>
    obtain ⟨m,z⟩ := List.nodup_cons.mp j
    rw [List.length_cons,Nat.succ_mul] at room ⊢
    change Safe d.G ((x,p x)::stars p l) k at s
    obtain ⟨b,i,t,z1,h⟩ := decorate_many hk r s (by omega)
    obtain ⟨g,y,a,z2,w⟩ := ih z t (by rw [i.count]; omega)
    refine ⟨g,by rw [add_comm]; exact i.trans y,a,z2 ∘ z1,fun f => ?_⟩
    rw [List.toFinset_cons,sum_insert (by simpa using m)]
    linarith only [h f,w f]

theorem plant (hk : 2 ≤ k) (r : ℕ) (S : Finset V) (p : V → V)
    (size : d.live.card ≤ k) (e : ∀ x ∈ S, p x ∈ d.G x)
    (room : d.live.card + S.card*tips r = Fintype.card V) :
    ∃ g : Net V, Ext d g (S.card*tips r) ∧ SimpleConnected g.G ∧ Excludes g.G (k+1) ∧
      InFamily g.G k ∧
      ∀ f : V → ℚ, E d.G f + 2*(c r-1)*(∑ x ∈ S, (f x-f (p x))^2) ≤ E g.G f := by
  have h := reserve_stars p S.nodup_toList size (by simpa using e)
  obtain ⟨g,a,l,u,t⟩ := plant_list hk r p S.nodup_toList h (by simpa using room.le)
  rw [toList_toFinset] at t
  rw [length_toList] at a
  exact ⟨g,a,(full l (a.count.trans room)).1,(full l (a.count.trans room)).2,
    ⟨g,rfl,eq_univ_of_card _ (a.count.trans room),u (.base p _ S.nodup_toList size (by simpa using e))⟩,t⟩

end Cover.Voltage.Strip
