module
public import PlanarCover.ResistanceReduction
/-! The short path in the sharp strip and the potential certificate
on the very same graph. The statement covers a strip of zero steps. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Strip
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {d : Net V}
    {x y a : V} {L : List (V × V)} {j : ℕ}

lemma add_vertex (s : Safe d.G ((x,y)::L)) (le : d.live.card < Fintype.card V)
    (j : ℕ) (h1 : d.level x ≤ j+1) (h2 : j ≤ d.level x+1)
    (h3 : d.level y ≤ j+1) (h4 : j ≤ d.level y+1) :
    ∃ (e : Net V) (w : V), Ext d e 1 ∧ w ∈ e.live ∧ e.level w = j ∧
      Safe e.G ((x,w)::(y,w)::L) ∧ Insert d e x y w := by
  obtain ⟨w,nw⟩ := room le
  obtain ⟨e,g,u,m,z⟩ := extend_net s nw j h1 h2 h3 h4
  have eq : e.live = insert w d.live :=
    (eq_of_subset_of_card_le (insert_subset m u.sub) (by rw [card_insert_of_notMem nw,u.count])).symm
  exact ⟨e,w,u,m,z,g ▸ s.ear (new_ear s nw),s.edges _ List.mem_cons_self,nw,g,eq⟩

lemma linked_step (r : ℕ) (s : Safe d.G [(x,y)]) (lx : d.level x = j) (ly : d.level y = j)
    (ao : a ∈ d.live) (walk : x ∈ ball d.G a j)
    (room : d.live.card + width r ≤ Fintype.card V) :
    ∃ (e : Net V) (u v : V), Ext d e (width r) ∧ Safe e.G [(u,v)] ∧
      e.level u = j+1 ∧ e.level v = j+1 ∧ u ∈ ball e.G a (j+1) ∧
      ∀ f : V → ℚ, E d.G f + 4*(mix r (f x) (f y) - mix r (f u) (f v)) ≤
        E e.G f + 2*mass r := by
  unfold width at room
  obtain ⟨e,u,h,ue,lu,t,i⟩ := add_vertex (s.turn d.sym) (by omega) (j+1)
    (by omega) (by omega) (by omega) (by omega)
  have eu : u ∈ ball e.G a (j+1) :=
    absorb _ j ((i.isometry _ i.both.2 _ ao j).mp walk)
      ((i.ear.mem _ _).mpr (.inr (.inr ⟨rfl,.inr rfl⟩)))
  obtain ⟨g,b,z,_,l⟩ := realize le_rfl r t (by rw [h.count]; omega)
  have f1 := (h.trans b).fix x (endpoints s).1
  have f2 := b.fix u ue
  obtain ⟨m,v,p,vm,lv,o,k⟩ := add_vertex z (by rw [b.count,h.count]; omega) (j+1)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨n,q,w,_,ydec⟩ := realize le_rfl r o (by rw [p.count,b.count,h.count]; omega)
  refine ⟨n,u,v,((h.trans b).trans p).trans q,w,?_,?_,?_,?_⟩
  · exact ((b.trans p |>.trans q).fix _ ue).trans lu
  · exact (q.fix _ vm).trans lv
  · have ga := b.sub (h.sub ao)
    have gu := b.sub ue
    exact (ydec.preserve.2 _ (p.sub gu) _ (p.sub ga) _).mp ((k.isometry _ gu _ ga _).mp
      ((l.preserve.2 _ ue _ (h.sub ao) _).mp eu))
  · intro f
    linarith only [i.cost f,l.lower f,k.cost f,ydec.lower f,
      jump r (f x) (f y) (f u) (f v),sq_nonneg (f u-f v)]

lemma linked_chain (q r : ℕ) (s : Safe d.G [(x,y)]) (lx : d.level x = j) (ly : d.level y = j)
    (ao : a ∈ d.live) (walk : x ∈ ball d.G a j)
    (room : d.live.card + q * width r ≤ Fintype.card V) :
    ∃ (e : Net V) (u v : V), Ext d e (q * width r) ∧ Safe e.G [(u,v)] ∧
      e.level u = j+q ∧ e.level v = j+q ∧ u ∈ ball e.G a (j+q) ∧
      ∀ f : V → ℚ, E d.G f + 4*(mix r (f x) (f y) - mix r (f u) (f v)) ≤
        E e.G f + 2*mass r*q := by
  induction q with
  | zero =>
    refine ⟨d,x,y,⟨Subset.rfl,by simp,fun _ _ => rfl⟩,s,lx,ly,walk,fun f => ?_⟩
    simp
  | succ q ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨e,u,v,h,t,lu,lv,i,b⟩ := ih (by omega)
    obtain ⟨g,w,z,c,t',lw,lz,k,l⟩ := linked_step r t lu lv (h.sub ao) i (by rw [h.count];omega)
    refine ⟨g,w,z,h.trans c,t',lw,lz,k,fun f => ?_⟩
    rw [Nat.cast_succ]
    linarith only [b f,l f]

theorem sharp_strip (q r : ℕ) :
    ∃ (G : Fin (order q r) → Finset (Fin (order q r))) (a b : Fin (order q r)),
      SimpleConnected G ∧ Excludes G 3 ∧ distance G a b = q+2 ∧
      resistance G a b ≤ 2 + (q:ℝ)/(mass r:ℝ) ∧
      ∀ f : Fin (order q r) → ℚ,
        4*mass r*(f a-f b) ≤ E G f + 2*mass r*((q:ℚ)+2*mass r) := by
  let V := Fin (order q r)
  have size : Fintype.card V = order q r := Fintype.card_fin _
  obtain ⟨x,_⟩ := room (S := (∅ : Finset V)) (by rw [size,card_empty];unfold order;omega)
  obtain ⟨y,hy⟩ := room (S := ({x} : Finset V)) (by rw [size,card_singleton];unfold order;omega)
  have ne : x ≠ y := by simpa [ne_comm] using hy
  have c : (seed ne).live.card = 2 := by simp [seed,ne]
  obtain ⟨d,a,t,ma,la,s,h⟩ := add_vertex (seed_safe ne) (by rw [c,size];unfold order;omega)
    0 le_rfl (Nat.zero_le _) le_rfl (Nat.zero_le _)
  have w : x ∈ ball d.G a 1 :=
    absorb d.G 0 (center _ _ _) ((h.ear.mem _ _).mpr (.inr (.inl ⟨rfl,.inl rfl⟩)))
  have lx : d.level x = 1 := t.fix _ (by simp [seed])
  have ly : d.level y = 1 := t.fix _ (by simp [seed])
  obtain ⟨e,u,v,i,j,lu,lv,m,k⟩ := linked_chain q r s.tail.tail lx ly ma w
    (by rw [t.count,c,size];unfold order;omega)
  obtain ⟨g,b,z,_,lb,o,l⟩ := add_vertex j (by rw [i.count,t.count,c,size];unfold order;omega)
    (q+2) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sc,ex⟩ := full o (by rw [z.count,i.count,t.count,c,size])
  have ga : g.level a = 0 := ((i.trans z).fix _ ma).trans la
  have ab : a ≠ b := by intro p;rw [p,lb] at ga;omega
  have upper : b ∈ ball g.G a (q+2) := by
    rw [show q+2=1+q+1 by omega]
    exact absorb _ _ ((l.isometry _ l.both.1 _ (i.sub ma) _).mp m)
      ((l.ear.mem _ _).mpr (.inr (.inr ⟨rfl,.inl rfl⟩)))
  have lower := distant (d := g) b a _ (distance_mem sc a b)
  rw [ga,lb,zero_add] at lower
  have test (f : V → ℚ) :
      4*mass r*(f a-f b) ≤ E g.G f + 2*mass r*((q:ℚ)+2*mass r) := by
    linarith only [h.cost f,nn (seed ne).G f,k f,l.cost f,
      at_start r (f a) (f x) (f y),at_end r (f b) (f u) (f v)]
  refine ⟨g.G,a,b,sc,ex,((Slabs.within sc).mp (ball_symm sc upper)).antisymm lower,?_,test⟩
  have l := lower_capacity (G := g.G) ab (K := 2*mass r/(q+2*mass r)) (by
    intro f fa fb
    rw [div_le_iff₀ (by have := mass_pos r; positivity),mul_comm (E _ _)]
    exact unit_bound _ _ (mass_pos r) a b test f fa fb)
  push_cast at l
  have pos : (0:ℝ) < mass r := by exact_mod_cast mass_pos r
  rw [resistance,← one_div,div_le_iff₀ (capacity_pos sc ab),add_mul,div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ pos]
  linarith only [(div_le_iff₀ (by positivity)).mp l]

end Cover.Voltage.Strip
end
