module
public import PlanarCover.ResistanceReduction
public import PlanarCover.StarExtension
/-! An exact trace of the Dirichlet form after decorating a set of
edges with distinct owners. No auxiliary vertices stay isolated
in the final graph. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d e : Net V} {k : ℕ}

def extraCost (S : Finset V) (p : V → V) (r : ℕ) (f : V → ℚ) :=
  2*(c r-1)*(∑ x ∈ S, (f x-f (p x))^2)

omit [Fintype V] in
lemma extra_insert {x : V} {S : Finset V} (nx : x ∉ S) (p : V → V) (r : ℕ) (f : V → ℚ) :
    extraCost (insert x S) p r f = 2*(c r-1)*(f x-f (p x))^2 + extraCost S p r f := by
  simp only [extraCost,sum_insert nx,mul_add]

structure Trace (d e : Net V) (S : Finset V) (p : V → V) (r : ℕ) : Prop where
  balls : SameBalls d e
  lower : ∀ f, E d.G f + extraCost S p r f ≤ E e.G f
  lift : ∀ f, ∃ g, (∀ x ∈ d.live, g x = f x) ∧ E e.G g = E d.G f + extraCost S p r f

lemma trace_list (hk : 2 ≤ k) (r : ℕ) (p : V → V)
    {L : List V} (j : L.Nodup) (s : Safe d.G (stars p L) k)
    (room : d.live.card + L.length*tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (L.length*tips r) ∧ Safe e.G [] k ∧
      (Raised k d (stars p L) → Raised k e []) ∧ Trace d e L.toFinset p r := by
  induction L generalizing d with
  | nil =>
    simp only [List.length_nil,zero_mul]
    exact ⟨d,⟨Subset.rfl,by simp,fun _ _ => rfl⟩,s,id,
      ⟨fun _ _ _ _ _ => Iff.rfl,by simp [extraCost],
        fun f => ⟨f,fun _ _ => rfl,by simp [extraCost]⟩⟩⟩
  | cons x l ih =>
    obtain ⟨m,z⟩ := List.nodup_cons.mp j
    have nx : x ∉ l.toFinset := by simpa using m
    rw [List.length_cons,Nat.succ_mul] at room ⊢
    change Safe d.G ((x,p x)::stars p l) k at s
    obtain ⟨b,i,t,z1,h⟩ := realize hk r s (by omega)
    obtain ⟨g,y,a,z2,u⟩ := ih z t (by rw [i.count]; omega)
    refine ⟨g,by rw [add_comm]; exact i.trans y,a,z2 ∘ z1,⟨?_,?_,?_⟩⟩
    · intro v hv w hw n
      exact (h.preserve.2 v hv w hw n).trans (u.balls v (i.sub hv) w (i.sub hw) n)
    · intro f
      rw [List.toFinset_cons,extra_insert nx,← add_assoc]
      exact (add_le_add_left (h.lower f) _).trans (u.lower f)
    intro f
    obtain ⟨v,q,cost⟩ := h.lift f
    obtain ⟨w,k,eq⟩ := u.lift v
    refine ⟨w,fun b hb => (k _ (i.sub hb)).trans (q _ hb),?_⟩
    have b : extraCost l.toFinset p r v = extraCost l.toFinset p r f := by
      unfold extraCost
      congr 1
      refine sum_congr rfl fun y hy => ?_
      have edge : p y ∈ d.G y := s.tail.edges (y,p y)
        (List.mem_map.mpr ⟨y,List.mem_toFinset.mp hy,rfl⟩)
      rw [q _ (d.present _ _ edge),q _ (d.present _ _ ((d.sym _ _).mp edge))]
    rw [eq,cost,b,List.toFinset_cons,extra_insert nx,add_assoc]

structure Reduction {W : Type} [Fintype W] [DecidableEq W]
    (G : V → Finset V) (H : W → Finset W) (i : V → W)
    (S : Finset V) (p : V → V) (r : ℕ) : Prop where
  inj : Function.Injective i
  metric : ∀ a b, distance H (i a) (i b) = distance G a b
  lower : ∀ g, E G (g ∘ i) + extraCost S p r (g ∘ i) ≤ E H g
  lift : ∀ f, ∃ g, g ∘ i = f ∧ E H g = E G f + extraCost S p r f

lemma distance_empty {G : V → Finset V} (sc : SimpleConnected G) (a b : V) (m : ℕ) :
    distance (emptyRoom G m) (.inl a) (.inl b) = distance G a b := by
  have sub (j : ℕ) (h : a ∈ ball G b j) :
      Sum.inl a ∈ ball (emptyRoom G m) (.inl b) j :=
    ball_map (G := G) (D := emptyRoom G m) Sum.inl
      (fun _ _ e => .inr (mem_image_of_mem Sum.inl e)) h
  have back (j : ℕ) (h : Sum.inl a ∈ ball (emptyRoom G m) (.inl b) j) : a ∈ ball G b j := by
    let p : V ⊕ Fin m → V := Sum.elim id (fun _ => b)
    have e (u v) (t : v ∈ emptyRoom G m u) : p u = p v ∨ p v ∈ G (p u) := by
      rcases u with u|u
      · obtain ⟨z,zv,rfl⟩ := mem_image.mp t
        exact .inr zv
      exact (notMem_empty _ t).elim
    exact ball_map p e h
  classical
  have z := connected_ball sc a b
  have t : ∃ j, Sum.inl a ∈ ball (emptyRoom G m) (.inl b) j :=
    ⟨_,sub _ (Nat.find_spec z)⟩
  rw [distance,dif_pos t,distance,dif_pos z]
  exact le_antisymm (Nat.find_min' t (sub _ (Nat.find_spec z)))
    (Nat.find_min' z (back _ (Nat.find_spec t)))

theorem plant_exact {G : V → Finset V} (sc : SimpleConnected G)
    (hk : 2 ≤ k) (size : Fintype.card V ≤ k) (r : ℕ)
    (S : Finset V) (p : V → V) (e : ∀ x ∈ S, p x ∈ G x) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : W → Finset W) (i : V → W),
      InFamily H k ∧ Fintype.card W = Fintype.card V + S.card*tips r ∧
        Reduction G H i S p r := by
  let m := S.card * tips r
  let W := V ⊕ Fin m
  let i : V → W := Sum.inl
  let u : W → W := Sum.elim (i ∘ p) Sum.inr
  let d := emptyNet (r := fun _ => 0) sc (by intros; decide) m
  have j : Function.Injective i := Sum.inl_injective
  have s : d.live.card = Fintype.card V :=
    (card_image_of_injective univ j).trans card_univ
  let T := S.image i
  have h : ∀ z ∈ T, u z ∈ d.G z := by
    intro z hz
    obtain ⟨v,w,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem i (e _ w)
  have room : d.live.card+T.card*tips r = Fintype.card W := by
    unfold T
    rw [s,card_image_of_injective S j,Fintype.card_sum,Fintype.card_fin]
  have init : Raised k d (stars u T.toList) :=
    .base u _ T.nodup_toList (s.trans_le size) (by simpa using h)
  obtain ⟨g,a,_,l,t⟩ := trace_list hk r u T.nodup_toList (init.safe hk) (by simpa using room.le)
  rw [length_toList] at a
  rw [toList_toFinset] at t
  refine ⟨W,_,_,g.G,i,⟨g,rfl,eq_univ_of_card _ (a.count.trans room),l init⟩,
    by rw [Fintype.card_sum,Fintype.card_fin],⟨j,?_,?_,?_⟩⟩
  · intro x y
    exact (t.balls.distance (mem_image_of_mem i (mem_univ x))
      (mem_image_of_mem i (mem_univ y))).symm.trans (distance_empty sc x y m)
  · intro f
    have q := t.lower f
    change E (emptyRoom G m) f + extraCost (S.image i) u r f ≤ _ at q
    rw [empty_energy,extraCost,sum_image j.injOn] at q
    exact q
  intro f
  let v : W → ℚ := Sum.elim f (fun _ => 0)
  obtain ⟨w,t,h⟩ := t.lift v
  refine ⟨w,funext (fun x => t _ (mem_image_of_mem i (mem_univ x))),?_⟩
  change E g.G w = E (emptyRoom G m) v + extraCost (S.image i) u r v at h
  rw [empty_energy,extraCost,sum_image j.injOn] at h
  exact h

end Cover.Voltage.Strip
