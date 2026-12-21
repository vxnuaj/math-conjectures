module
public import PlanarCover.Sharp
/-! Parallel branches. A temporary edge is only used when counting
common neighbours. It does not enter the electrical network. -/
@[expose] public section
namespace Cover.Voltage.Parallel
open Finset Five Strip

variable {V : Type} [DecidableEq V] {G : V → Finset V}
    {a b x y : V} {A B S T : Finset V} {k s : ℕ}

def aug (G : V → Finset V) (a b x : V) :=
  G x ∪ (if x = a then {b} else ∅) ∪ (if x = b then {a} else ∅)

lemma aug_mem : y ∈ aug G a b x ↔ y ∈ G x ∨ x = a ∧ y = b ∨ x = b ∧ y = a := by
  unfold aug
  split_ifs <;> simp_all <;> tauto

lemma aug_sym (sym : Sym G) : Sym (aug G a b) := by
  intro u v
  rw [aug_mem,aug_mem,sym u v]
  tauto

def Split (a b : V) (A B : Finset V) :=
  a ∈ A ∧ b ∈ B ∨ b ∈ A ∧ a ∈ B

/-- k bounds the count in the augmented graph. s is allowed to be smaller
when the two sets contain opposite terminals. -/
structure Limits (G : V → Finset V) (a b : V) (k s : ℕ) : Prop where
  global : Thin (aug G a b) k
  split : ∀ A B T : Finset V, conn (aug G a b) A → conn (aug G a b) B →
    Disjoint A B → Common (aug G a b) A B T → Split a b A B → T.card ≤ s

lemma Limits.original (l : Limits G a b k s) : Thin G k := by
  have co (S) (h : conn G S) : conn (aug G a b) S := fun c e =>
    h c fun x y hx hy ed => e x y hx hy (aug_mem.mpr (.inl ed))
  have adj' (S) (v : V) (h : adj G S v) : adj (aug G a b) S v := by
    obtain ⟨u,hu,e⟩ := h
    exact ⟨_,hu,aug_mem.mpr (.inl e)⟩
  intro X Y U cx cy d t
  exact l.global _ _ _ (co _ cx) (co _ cy) d (fun v hv => by
    obtain ⟨r,p,h,g⟩ := t v hv
    exact ⟨r,p,adj' _ _ h,adj' _ _ g⟩)

lemma path_limits (h : Safe (aug G a b) [(a,b)]) : Limits G a b 2 1 := by
  refine ⟨h.thin,?_⟩
  intro X Y U cx cy d t z
  have p : X.Nonempty := by rcases z with z|z <;> exact ⟨_,z.1⟩
  have q : Y.Nonempty := by rcases z with z|z <;> exact ⟨_,z.2⟩
  have w := h.bound _ _ _ p q cx cy d t
  have e : fee X Y a b = 1 := by
    unfold Split at z
    unfold fee
    rw [if_pos (by tauto)]
  simp only [load,e] at w
  omega

lemma no_span (c : conn (aug G a b) S) (h : ¬(a ∈ S ∧ b ∈ S)) : conn G S := by
  intro f e
  apply c f
  intro u v hu hv p
  rcases aug_mem.mp p with w|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e _ _ hu hv w
  · exact (h ⟨hu,hv⟩).elim
  · exact (h ⟨hv,hu⟩).elim

lemma no_terminal (h : adj (aug G a b) S x) (u : x ≠ a) (v : x ≠ b) : adj G S x := by
  obtain ⟨y,hy,e⟩ := h
  exact ⟨_,hy,(aug_mem.mp e).resolve_right (by tauto)⟩

lemma off_poles (t : Common (aug G a b) A B T) (m : ∀ x ∈ T, x ≠ a ∧ x ≠ b) :
    Common G A B T := by
  intro x hx
  obtain ⟨u,v,l,r⟩ := t _ hx
  exact ⟨u,v,no_terminal l (m _ hx).1 (m _ hx).2,no_terminal r (m _ hx).1 (m _ hx).2⟩

lemma separate (l : Thin G k)
    (ca : conn (aug G a b) A) (cb : conn (aug G a b) B)
    (d : Disjoint A B) (t : Common (aug G a b) A B T) (z : Split a b A B) :
    T.card ≤ k := by
  have w := disjoint_left.mp d
  unfold Split at z
  have u := no_span ca (by grind)
  have v := no_span cb (by grind)
  refine l _ _ _ u v d (off_poles t ?_)
  intro x hx
  obtain ⟨p,q,_⟩ := t _ hx
  grind

variable [Fintype V]

lemma split_side (sym : Sym G) (c : conn (aug G a b) S)
    (p : a ∈ S) (q : b ∈ S) : ∃ X Y, conn G X ∧ conn G Y ∧ S = X ∪ Y := by
  have piece (v) (hv : v ∈ S) :
      ∃ X, v ∈ X ∧ X ⊆ S ∧ conn G X ∧ ∀ x, adj G X x → x ∈ S → x ∈ X := by
    obtain ⟨X,sub,co,incl,cl⟩ := hull (fun x => x ∈ S) (one G v) (by simpa using hv)
    exact ⟨X,sub (mem_singleton_self _),fun _ => incl _,co,cl⟩
  obtain ⟨X,u,sub,cx,hx⟩ := piece a p
  obtain ⟨Y,v,suy,cy,hy⟩ := piece b q
  have e (i j) (hi : i ∈ S) (hj : j ∈ S) (ij : j ∈ aug G a b i)
      (h : i ∈ X ∪ Y) : j ∈ X ∪ Y := by
    rcases aug_mem.mp ij with edge|⟨_,rfl⟩|⟨_,rfl⟩
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (hx _ ⟨_,h,edge⟩ hj)
      · exact mem_union_right _ (hy _ ⟨_,h,edge⟩ hj)
    · exact mem_union_right _ v
    · exact mem_union_left _ u
  refine ⟨X,Y,cx,cy,Subset.antisymm ?_ (union_subset sub suy)⟩
  intro i hi
  have f := c (fun j => decide (j ∈ X ∪ Y))
    (fun x y px py xy => decide_eq_decide.mpr
      ⟨e x y px py xy,e y x py px ((aug_sym sym _ _).mp xy)⟩) a i p hi
  exact of_decide_eq_true (f ▸ decide_eq_true (mem_union_left Y u))

lemma spanning (sym : Sym G) (l : Thin G k)
    (ca : conn (aug G a b) A) (cb : conn (aug G a b) B)
    (d : Disjoint A B) (t : Common (aug G a b) A B T) (z : a ∈ A ∧ b ∈ A) :
    T.card ≤ k+k := by
  classical
  have e := no_span cb fun w => disjoint_left.mp d z.1 w.1
  have h := off_poles t (by
    intro x hx
    have r := (t _ hx).1
    exact ⟨by rintro rfl;exact r z.1,by rintro rfl;exact r z.2⟩)
  obtain ⟨X,Y,cx,cy,eq⟩ := split_side sym ca z.1 z.2
  subst A
  let U (Z : Finset V) := T.filter (adj G Z)
  have cost (Z) (co : conn G Z) (s : Z ⊆ X ∪ Y) : (U Z).card ≤ k := by
    refine l Z B _ co e (d.mono_left s) ?_
    intro x hx
    obtain ⟨tx,i⟩ := mem_filter.mp hx
    obtain ⟨r,q,_,j⟩ := h _ tx
    exact ⟨fun u => r (s u),q,i,j⟩
  have cover : T ⊆ U X ∪ U Y := by
    intro x hx
    obtain ⟨y,hy,p⟩ := (h _ hx).2.2.1
    rcases mem_union.mp hy with o|o
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,y,o,p⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,y,o,p⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cost X cx (subset_union_left)) (cost Y cy (subset_union_right))))

theorem general_limits (sym : Sym G) (l : Thin G k) (hk : 2 ≤ k) (a b : V) :
    Limits G a b (k+k) k := by
  refine ⟨?_,fun _ _ _ => separate l⟩
  intro X Y U cx cy d t
  by_cases h : a ∈ X ∧ b ∈ X
  · exact spanning sym l cx cy d t h
  by_cases g : a ∈ Y ∧ b ∈ Y
  · refine spanning sym l cy cx d.symm ?_ g
    intro x hx
    obtain ⟨p,q,e,f⟩ := t _ hx
    exact ⟨q,p,f,e⟩
  let Z := U \ {a,b}
  have p : Z.card ≤ k := by
    refine l X Y _ (no_span cx h) (no_span cy g) d (off_poles (a := a) (b := b) (T := Z) ?_ ?_)
    · exact fun _ i => t _ (mem_sdiff.mp i).1
    · intro x hx
      have w := (mem_sdiff.mp hx).2
      simp only [mem_insert,mem_singleton,not_or] at w
      exact w
  have q : U ⊆ Z ∪ {a,b} := by unfold Z;grind
  have u := (card_le_card q).trans (card_union_le _ _)
  have t2 : ({a,b} : Finset V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  omega

theorem strip_limits (sym : Sym G) (l : Thin G 2) (a b : V) : Limits G a b 4 2 :=
  general_limits sym l le_rfl a b

end Cover.Voltage.Parallel
