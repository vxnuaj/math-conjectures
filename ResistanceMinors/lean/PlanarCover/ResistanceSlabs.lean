module
public import PlanarCover.ResistanceFacts
/-! Interfaces for the statements of the slab lemmas. A root with
several vertices is retained as a connected set in the torso. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V} {R U A B X : Finset V}
    {k p m : ℕ} {f : V → ℚ} {r : V → ℕ}

lemma torso_connected (sym : Sym G) (co : conn G (R ∪ U)) (d : Disjoint U R) :
    conn (torso G R U) R := by
  intro c e x y i j
  let P := R.filter (fun z => c z = c x)
  have a : P ⊆ R := filter_subset _ _
  have b : P.Nonempty := ⟨x,mem_filter.mpr ⟨i,rfl⟩⟩
  have cl (v) (u : v ∈ R) (t : adj (torso G R U) P v) : v ∈ P := by
    obtain ⟨z,l,w⟩ := t
    exact mem_filter.mpr ⟨u,(e _ _ (a l) u w).symm.trans (mem_filter.mp l).2⟩
  exact (mem_filter.mp (t_reach sym co a b cl d j)).2.symm

variable [Fintype V]

/-- The two counts use the same torso. R consists of B and all the
marks, U consists of the deleted vertices. -/
theorem root_and_high (sym : Sym G) (th : Thin G k) (cb : conn G B)
    (nb : B.Nonempty) (ca : conn G A) (cu : conn G (R ∪ U))
    (br : B ⊆ R) (ar : Disjoint A R) (au : Disjoint A U) (ur : Disjoint U R)
    (hits : ∀ x ∈ R, x ∉ B → adj G A x) :
    ((R \ B).filter (fun x => 3 ≤ (torso G R U x).card)).card ≤ 5*k ∧
    (front (torso G R U) R B).card ≤ k :=
  ⟨wide_count sym th cb nb ca cu br ar au ur hits (filter_subset _ _)
    (fun _ i => (mem_filter.mp i).2),front_count th ca br ar au ur (t_root cb br U) hits⟩

/-- Fee counts a crossing edge in only the A-to-B direction. -/
theorem sparse_contacts (cl : Clean G) (th : Thin G k)
    (ca : conn G A) (cb : conn G B) (nb : B.Nonempty) (d : Disjoint A B)
    (pp : 1 ≤ p) (ex : Allow G A B p) :
    ∃ f, Fixed A B f ∧ E G f / 2 ≤ total G (fee A B) + 13*p*k := by
  obtain ⟨g,b,z⟩ := sparse_side cl th ca cb nb d pp ex
  refine ⟨g,b,?_⟩
  have s : total G (free A B g) = E G g - total G (tag A B) := by
    simp only [total,free,E,sum_sub_distrib]
  rw [s] at z
  linarith only [z,count_fee cl.2 A B]

theorem both_maxima (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) :
    (∑ x ∈ interior X A B, incoming G f x) ≤ 18*k ∧
    (∑ x ∈ interior X A B, incoming G (flipV f) x) ≤ 18*k := by
  refine ⟨maximal_current h o cl th,?_⟩
  have z : interior X A B = interior X B A := by rw [interior,union_comm,interior]
  rw [z]
  exact maximal_current h.dual o.flip cl th

lemma from_set (sc : SimpleConnected G) (na : A.Nonempty) {d : ℕ}
    (far : ∀ x ∈ A, ∀ y ∈ B, d ≤ distance G y x) :
    Heights G A B (fun z => A.inf' na (fun x => distance G z x)) d := by
  refine ⟨?_,?_,?_⟩
  · intro x i
    apply Nat.eq_zero_of_le_zero
    exact (inf'_le (fun v => distance G x v) i).trans ((within sc).mp (center _ _ _))
  · intro y h
    exact le_inf' _ _ fun x i => far x i y h
  intro x y e
  obtain ⟨v,i,u⟩ := exists_mem_eq_inf' na (fun z => distance G x z)
  rw [u]
  exact (inf'_le (fun z => distance G y z) i).trans (next_dist sc e v)

theorem long_slab (sc : SimpleConnected G) (th : Thin G k) (pk : 0 < k)
    (pm : 0 < m) (scale : k ≤ m^3)
    (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (far : ∀ x ∈ A, ∀ y ∈ B, 4*m ≤ distance G y x) :
    ∃ f, Fixed A B f ∧ E G f / 2 ≤ 369*k := by
  obtain ⟨g,t,e⟩ := power_slab ⟨sc.1,sc.2.1⟩ th pk pm scale ca na cb nb (from_set sc na far)
  exact ⟨g,t,by linarith only [e]⟩

/-- A capped distance also works on components disjoint from A.
Membership in ball G x i means reachability in at most i steps. -/
theorem separated_slab (cl : Clean G) (th : Thin G k) (pk : 0 < k)
    (pm : 0 < m) (scale : k ≤ m^3)
    (ca : conn G A) (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty)
    (far : ∀ x ∈ A, ∀ y ∈ B, ∀ i < 4*m, y ∉ ball G x i) :
    ∃ f, Fixed A B f ∧ E G f / 2 ≤ 369*k := by
  classical
  let P (v : V) (i : ℕ) := 4*m ≤ i ∨ ∃ x ∈ A, v ∈ ball G x i
  have has (v) : ∃ i, P v i := ⟨4*m, .inl le_rfl⟩
  let l (v) := Nat.find (has v)
  have height : Heights G A B l (4*m) := by
    refine ⟨fun x i => Nat.eq_zero_of_le_zero
      (Nat.find_min' (has x) (.inr ⟨x,i,center G x 0⟩)),?_,?_⟩
    · intro y j
      by_contra! h
      obtain ⟨x,i,e⟩ := (Nat.find_spec (has y)).resolve_left (not_le.mpr h)
      exact far x i y j _ h e
    · intro x y e
      apply Nat.find_min' (has y)
      rcases Nat.find_spec (has x) with h | ⟨v,i,a⟩
      · exact .inl (h.trans (Nat.le_succ _))
      exact .inr ⟨v,i,absorb G _ a e⟩
  obtain ⟨g,u,b⟩ := power_slab cl th pk pm scale ca na cb nb height
  exact ⟨g,u,by linarith only [b]⟩

end Cover.Voltage.Slabs
end
