module
public import PlanarCover.ParallelCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Extending a marked path. The virtual end edge remains available for
the next extension and is never counted in the energy. -/
@[expose] public section
namespace Cover.Voltage.Parallel
open Finset Five Strip

variable {V : Type} [DecidableEq V] {G H : V → Finset V} {a b x y w : V}
    {d e : Net V} {L : List (V × V)}

lemma restrict_marks (h : Safe G L) (sub : ∀ u v, v ∈ H u → v ∈ G u)
    (keep : ∀ z ∈ L, z.2 ∈ H z.1) : Safe H L := by
  have co (S) (c : conn H S) : conn G S := by
    intro f eq
    exact c f (fun i j hi hj e => eq i j hi hj (sub i j e))
  have lift (S v) (h : adj H S v) : adj G S v := by
    obtain ⟨u,hu,ev⟩ := h
    exact ⟨u,hu,sub _ _ ev⟩
  refine ⟨keep,?_⟩
  intro A B T p q ca cb dis v
  refine h.bound _ _ _ p q (co _ ca) (co _ cb) dis ?_
  intro i hi
  obtain ⟨m,n,l,r⟩ := v _ hi
  exact ⟨m,n,lift _ _ l,lift _ _ r⟩

lemma extra_ear (h : Ear G H x y w) (p : a ≠ w) (q : b ≠ w) :
    Ear (aug G a b) (aug H a b) x y w := by
  refine ⟨aug_sym h.sym,aug_mem.mpr (.inl h.edge),h.distinct,?_,?_⟩
  · intro u t
    exact (aug_mem.mp t).elim (h.iso _) fun i =>
      i.elim (fun m => q m.2.symm) (fun m => p m.2.symm)
  intro u v
  rw [aug_mem,aug_mem,h.mem]
  tauto

lemma add_last (h : Safe (aug d.G a b) [(a,b)]) (ne : a ≠ b)
    (ao : a ∈ d.live) (bo : b ∈ d.live) (nw : w ∉ d.live) :
    Safe (aug (aug d.G b w) a w) [(b,w),(a,w)] := by
  have aw : a ≠ w := fun e => nw (e ▸ ao)
  have bw : b ≠ w := fun e => nw (e ▸ bo)
  have fresh (v) : w ∉ aug d.G a b v := by
    rw [aug_mem]
    have u : w ∉ d.G v := fun t => nw (d.present _ _ ((d.sym _ _).mp t))
    grind
  let K := aug (aug (aug d.G a b) b w) a w
  have ear : Ear (aug d.G a b) K a b w := by
    refine ⟨aug_sym d.sym,aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩)),ne,fresh,?_⟩
    intro u v
    unfold K
    rw [aug_mem,aug_mem]
    tauto
  have sw : Safe K [(b,w),(a,w)] := by
    have t := h.ear ear
    refine ⟨?_,?_⟩
    · intro z m
      exact t.edges z (by simpa [or_comm] using m)
    intro A B T e f g i j p
    have l := t.bound _ _ _ e f g i j p
    simp only [load] at l ⊢
    omega
  apply restrict_marks sw
  · intro u v t
    unfold K
    rw [aug_mem,aug_mem,aug_mem]
    rw [aug_mem,aug_mem] at t
    tauto
  intro z m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact aug_mem.mpr (.inl (aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))))
  · exact aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))

variable [Fintype V]

lemma decorate_both (r : ℕ) (s : Safe d.G ((x,y)::L))
    (t : Safe (aug d.G a b) ((x,y)::(L ++ [(a,b)])))
    (ao : a ∈ d.live) (bo : b ∈ d.live)
    (room : d.live.card + tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (tips r) ∧ Safe e.G L ∧ Safe (aug e.G a b) (L ++ [(a,b)]) ∧
      ∀ f : V → ℚ, E d.G f + 2*(c r-1)*(f x-f y)^2 ≤ E e.G f := by
  induction r generalizing d x y L with
  | zero =>
    exact ⟨d,⟨Subset.rfl,rfl,fun _ _ => rfl⟩,s.tail,t.tail,fun f => by simp [c]⟩
  | succ r ih =>
    rw [tips] at room
    have exy : y ∈ d.G x := s.edges _ List.mem_cons_self
    obtain ⟨w,nw⟩ := Strip.room (S := d.live) (by omega)
    obtain ⟨e,q,u,_,_⟩ := extend_net s nw (d.level x)
      (by omega) (by omega) (d.lip _ _ ((d.sym _ _).mp exy)) (d.lip _ _ exy)
    have ae : a ≠ w := fun p => nw (p ▸ ao)
    have be : b ≠ w := fun p => nw (p ▸ bo)
    have r0 : Ear d.G e.G x y w := by rw [q]; exact new_ear s nw
    have r1 := s.ear r0
    have r2 := t.ear (extra_ear r0 ae be)
    obtain ⟨g,j,h,o,l⟩ := ih r1 r2 (u.sub ao) (u.sub bo) (by rw [u.count]; omega)
    obtain ⟨z,k,v,p,yq⟩ := ih h o (j.sub (u.sub ao)) (j.sub (u.sub bo))
      (by rw [j.count,u.count]; omega)
    refine ⟨z,(u.trans j).trans k,v,p,fun f => ?_⟩
    have t0 := growth s nw f
    rw [← q] at t0
    linarith only [t0,l f,yq f,midpoint r (f x) (f y) (f w)]

end Cover.Voltage.Parallel
