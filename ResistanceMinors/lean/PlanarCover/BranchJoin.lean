module
public import PlanarCover.BranchView
public import PlanarCover.OneSum
/-! Terminal identification and the two common-neighbour bounds. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five Strip

variable {V U W : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {G : V → Finset V} {H : U → Finset U} {K : W → Finset W} {a b : V} {c d : U}
    {f : V → W} {g : U → W} {A B T : Finset W} {k l s t : ℕ}

structure Merge (G : V → Finset V) (a b : V) (H : U → Finset U) (c d : U)
    (K : W → Finset W) (f : V → W) (g : U → W) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  start : f a = g c
  stop : f b = g d
  meet : ∀ x y, f x = g y → x = a ∧ y = c ∨ x = b ∧ y = d
  all : ∀ w, w ∈ ran f ∨ w ∈ ran g
  edges : ∀ u v, v ∈ K u ↔ embeddedEdge G f u v ∨ embeddedEdge H g u v

namespace Merge
variable (m : Merge G a b H c d K f g)
include m

omit [DecidableEq V] [DecidableEq U] in
lemma rev : Merge H c d G a b K g f :=
  ⟨m.right,m.left,m.start.symm,m.stop.symm,
    fun _ _ e => (m.meet _ _ e.symm).imp And.symm And.symm,
    fun z => (m.all z).symm,fun u v => (m.edges u v).trans or_comm⟩

omit [DecidableEq V] [DecidableEq U] in
lemma connected (p : SimpleConnected G) (q : SimpleConnected H) : SimpleConnected K := by
  have back (x y) (e : y ∈ K x) : x ∈ K y := by
    rw [m.edges] at e ⊢
    rcases e with ⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩
    · exact Or.inl ⟨_,_,(p.2.1 _ _).mp h,rfl,rfl⟩
    · exact Or.inr ⟨_,_,(q.2.1 _ _).mp h,rfl,rfl⟩
  refine ⟨?_,fun x y => ⟨back x y,back y x⟩,?_⟩
  · intro x h
    rcases (m.edges x x).mp h with ⟨u,v,e,w,z⟩|⟨u,v,e,w,z⟩
    · exact p.1 _ ((m.left (z.trans w.symm)) ▸ e)
    · exact q.1 _ ((m.right (z.trans w.symm)) ▸ e)
  intro z eq x y _ _
  have same (u) : z u = z (f a) := by
    rcases m.all u with h|h
    · obtain ⟨i,rfl⟩ := mem_ran.mp h
      exact p.2.2 (z ∘ f) (fun s t _ _ e =>
        eq _ _ trivial trivial ((m.edges _ _).mpr (.inl ⟨s,t,e,rfl,rfl⟩))) i a trivial trivial
    · obtain ⟨i,rfl⟩ := mem_ran.mp h
      rw [m.start]
      exact q.2.2 (z ∘ g) (fun s t _ _ e =>
        eq _ _ trivial trivial ((m.edges _ _).mpr (.inr ⟨s,t,e,rfl,rfl⟩))) i c trivial trivial
  exact (same x).trans (same y).symm

omit [DecidableEq U] in
lemma view (sym : Sym K) (no : ∀ x, x ∉ H x) : View G a b (aug K (f a) (f b)) f := by
  refine ⟨m.left,aug_sym sym,?_,?_⟩
  · intro x y h
    rw [aug_mem,m.edges] at h
    rw [aug_mem]
    rcases h with (⟨i,j,e,u,v⟩|⟨i,j,e,u,v⟩)|⟨u,v⟩|⟨u,v⟩
    · rw [← m.left u,← m.left v]; exact Or.inl e
    · rcases m.meet x i u.symm with ⟨p,rfl⟩|⟨p,rfl⟩ <;>
        rcases m.meet y j v.symm with ⟨q,rfl⟩|⟨q,rfl⟩
      · exact (no _ e).elim
      · exact Or.inr (.inl ⟨p,q⟩)
      · exact Or.inr (.inr ⟨p,q⟩)
      · exact (no _ e).elim
    · exact Or.inr (.inl ⟨m.left u,m.left v⟩)
    · exact Or.inr (.inr ⟨m.left u,m.left v⟩)
  intro x y h out
  rw [aug_mem,m.edges] at h
  rcases h with (⟨i,j,_,_,rfl⟩|⟨i,j,_,u,_⟩)|⟨u,_⟩|⟨u,_⟩
  · exact (out (ran_point _ _)).elim
  · exact (m.meet x i u.symm).imp And.left And.left
  · exact Or.inl (m.left u)
  · exact Or.inr (m.left u)

lemma through (sym : Sym K) (p : SimpleConnected G) (q : SimpleConnected H)
    (h : Limits G a b k s) (w : Limits H c d l t)
    (ca : conn (aug K (f a) (f b)) A) (cb : conn (aug K (f a) (f b)) B)
    (dis : Disjoint A B) (v : Common (aug K (f a) (f b)) A B T) (z : Split (f a) (f b) A B) :
    T.card ≤ s+t := by
  have xr := m.view sym q.1
  have yr := m.rev.view sym p.1
  rw [← m.start,← m.stop] at yr
  have x := xr.through h ca cb dis v z
  have y := yr.through w ca cb dis v (by rwa [← m.start,← m.stop])
  have cover : T ⊆ (pre f T).image f ∪ (pre g T).image g := by
    intro u hu
    rcases m.all u with i|i <;> obtain ⟨j,rfl⟩ := mem_ran.mp i
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_pre.mpr hu,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_pre.mpr hu,rfl⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans x) (card_image_le.trans y)))

lemma internal (sym : Sym K) (p : SimpleConnected G) (q : SimpleConnected H)
    (h : Limits G a b k s) (w : Limits H c d l t)
    (two : 2 ≤ k) (two' : 2 ≤ l)
    (ca : conn (aug K (f a) (f b)) A) (cb : conn (aug K (f a) (f b)) B)
    (dis : Disjoint A B) (v : Common (aug K (f a) (f b)) A B T)
    (z : f a ∉ A ∧ f b ∉ A) : T.card ≤ max k l := by
  rcases T.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · simp
  obtain ⟨i,hi,_⟩ := (v _ hu).2.2.1
  rcases m.all i with ix|ix <;> obtain ⟨j,rfl⟩ := mem_ran.mp ix
  · exact le_max_of_le_left ((m.view sym q.1).one_side h two ca cb dis v z
      (nonempty_iff_ne_empty.mp ⟨j,mem_pre.mpr hi⟩))
  · have yr := m.rev.view sym p.1
    rw [← m.start,← m.stop] at yr
    exact le_max_of_le_right (yr.one_side w two' ca cb dis v
      (by rwa [← m.start,← m.stop]) (nonempty_iff_ne_empty.mp ⟨j,mem_pre.mpr hi⟩))

theorem compose (p : SimpleConnected G) (q : SimpleConnected H)
    (h : Limits G a b k s) (w : Limits H c d l t) (two : 2 ≤ k) (two' : 2 ≤ l) :
    Limits K (f a) (f b) (max (max k l) (s+t)) (s+t) := by
  have sym := (m.connected p q).2.1
  refine ⟨?_,fun _ _ _ => m.through sym p q h w⟩
  intro X Y U cx cy dis v
  by_cases z : Split (f a) (f b) X Y
  · exact le_max_of_le_right (m.through sym p q h w cx cy dis v z)
  have r := disjoint_left.mp dis
  unfold Split at z
  by_cases u : f a ∉ X ∧ f b ∉ X
  · exact le_max_of_le_left (m.internal sym p q h w two two' cx cy dis v u)
  have b' : f a ∉ Y ∧ f b ∉ Y := by grind
  apply le_max_of_le_left
  refine m.internal sym p q h w two two' cy cx dis.symm ?_ b'
  intro x hx
  obtain ⟨j,o,l,r⟩ := v _ hx
  exact ⟨o,j,r,l⟩

end Merge
end Cover.Voltage.Parallel
end
