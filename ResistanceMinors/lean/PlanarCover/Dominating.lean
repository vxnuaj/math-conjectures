module
public import PlanarCover.Colour
public import PlanarCover.Nested
/-! Two disjoint connected sets dominate the large white class. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B I X Y P Q : Finset V} {p k : ℕ} {x y : V} {r : V → ℕ}

def Request (G : V → Finset V) (p : ℕ) (B X I : Finset V)
    (r : V → ℕ) (x : V) (T : Finset V) :=
  ∀ (Y : Finset V) (f : V → Fin 3) (a : Fin 3),
    (p ≤ T.card → polychrome T f) →
    B ⊆ Y →
    (∀ z ∈ X \ I, adj G Y z → z ∈ Y) →
    (∀ z ∈ I, r z < r x → f z = a → z ∈ Y) → adj G Y x

lemma request (h : Growth G p B X r) (sym : Sym G) (sub : I ⊆ X \ B) (m : x ∈ I) :
    ∃ T, Request G p B X I r x T := by
  obtain ⟨hx,b⟩ := mem_sdiff.mp (sub m)
  rcases h.added _ hx b with g|g
  · obtain ⟨z,hz,e⟩ := g
    exact ⟨∅,fun Y _ _ _ s _ _ => ⟨z,s hz,e⟩⟩
  by_cases t : G x ∩ prior X r x ⊆ I
  · refine ⟨G x ∩ prior X r x,fun Y f a h _ _ old => ?_⟩
    obtain ⟨w,hw,rw⟩ := h g a
    obtain ⟨e,v⟩ := mem_inter.mp hw
    exact ⟨w,old _ (t hw) (mem_filter.mp v).2 rw,(sym _ _).mp e⟩
  obtain ⟨y,j,n⟩ := not_subset.mp t
  obtain ⟨e,v⟩ := mem_inter.mp j
  obtain ⟨m',l⟩ := mem_filter.mp v
  have yu := mem_sdiff.mpr ⟨m',n⟩
  obtain ⟨z,cz,le,o⟩ := h.first yu
  have q (Y : Finset V) (cl : ∀ z ∈ X \ I, adj G Y z → z ∈ Y)
      (zy : z ∈ Y) : adj G Y x := by
    have b : cell G (X \ I) y ⊆ Y :=
      closed_reach sym (cell_conn _ _ _) zy cz (fun u hu w ew sw =>
        cl _ (cell_sub _ _ _ sw) ⟨u,hu,ew⟩)
    exact ⟨y,b (cell_mem G yu),(sym _ _).mp e⟩
  rcases o with zb|⟨u,i,j⟩|⟨T,it,pt,d⟩
  · exact ⟨∅,fun Y _ _ _ s cl _ => q Y cl (s zb)⟩
  · exact ⟨∅,fun Y _ _ _ s cl _ => q Y cl (cl z (cell_sub _ _ _ cz) ⟨u,s i,j⟩)⟩
  · refine ⟨T,fun Y f a h _ cl old => q Y cl (cl z (cell_sub _ _ _ cz) ?_)⟩
    obtain ⟨w,hw,fw⟩ := h pt a
    obtain ⟨wz,lw⟩ := d w hw
    exact ⟨w,old w (it hw) (by omega) fw,(sym _ _).mp wz⟩

lemma family (h : Growth G p B X r) (sym : Sym G) (sub : I ⊆ X \ B) :
    ∃ t : V → Finset V, ∀ x ∈ I, Request G p B X I r x (t x) := by
  have z (x : V) : ∃ T, x ∈ I → Request G p B X I r x T := by
    by_cases m : x ∈ I
    · obtain ⟨T,u⟩ := request h sym sub m
      exact ⟨_,fun _ => u⟩
    exact ⟨∅,fun g => (m g).elim⟩
  choose t ht using z
  exact ⟨t,ht⟩

variable [Fintype V]

lemma dominate (c : conn G B) (h : Growth G p B X r) (sub : I ⊆ X \ B)
    {t : V → Finset V} (req : ∀ x ∈ I, Request G p B X I r x (t x))
    {f : V → Fin 3} (ok : ∀ x ∈ I, p ≤ (t x).card → polychrome (t x) f)
    (a : Fin 3) : ∃ Y ⊆ X, conn G Y ∧ B ⊆ Y ∧ (∀ x ∈ I, adj G Y x) ∧
      ∀ x ∈ I, x ∈ Y → f x = a := by
  obtain ⟨Y,b,cy,v,cl⟩ := hull (fun x => x ∈ X ∧ (x ∈ I → f x = a)) c
    (fun _ e => ⟨h.inc e,fun m => ((mem_sdiff.mp (sub m)).2 e).elim⟩)
  have ins : ∀ z ∈ X \ I, adj G Y z → z ∈ Y := by
    intro z m g
    exact cl _ g ⟨(mem_sdiff.mp m).1,fun j => ((mem_sdiff.mp m).2 j).elim⟩
  have touch (n : ℕ) (x : V) (hx : x ∈ I) (lt : r x ≤ n) : adj G Y x := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      apply req _ hx Y f a (ok _ hx) b ins
      intro z m l e
      exact cl _ (ih _ (l.trans_le lt) z m le_rfl) ⟨(mem_sdiff.mp (sub m)).1,fun _ => e⟩
  exact ⟨Y,fun _ e => (v _ e).1,cy,b,fun x e => touch _ x e le_rfl,fun x e g => (v _ g).2 e⟩

theorem no_large (sym : Sym G) (th : Thin G k) (pos : 0 < k) (big : 24*k*2^p < 3^p)
    (ca : conn G A) (cb : conn G B) (d : Disjoint A X)
    (u : Growth G p A (A ∪ I) r) {s : V → ℕ} (v : Growth G p B X s)
    (i : I ⊆ X \ B) : I.card ≠ 4*k := by
  intro sz
  have j : I ⊆ (A ∪ I) \ A := fun _ h => mem_sdiff.mpr
    ⟨mem_union_right _ h,disjoint_left.mp d.symm (mem_sdiff.mp (i h)).1⟩
  obtain ⟨l,L⟩ := family u sym j
  obtain ⟨t,T⟩ := family v sym i
  have c : (I.image l ∪ I.image t).card ≤ 8*k := by
    have e := (card_union_le (I.image l) (I.image t)).trans
      (Nat.add_le_add card_image_le card_image_le)
    omega
  obtain ⟨f,g⟩ := palette c big
  obtain ⟨a,b,w,ne,wa,wb,more⟩ := large_white sz pos f
  obtain ⟨P,mp,cp,_,ap,hp⟩ :=
    dominate ca u j L (fun _ h => g _ (mem_union_left _ (mem_image_of_mem _ h))) a
  obtain ⟨Q,mq,cq,_,aq,hq⟩ :=
    dominate cb v i T (fun _ h => g _ (mem_union_right _ (mem_image_of_mem _ h))) b
  have pq : Disjoint P Q := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have z := (mem_union.mp (mp hx)).resolve_left (disjoint_left.mp d.symm (mq hy))
    exact ne ((hp x z hx).symm.trans (hq x z hy))
  apply more.not_ge
  refine th _ _ _ cp cq pq ?_
  intro x e
  obtain ⟨xi,eq⟩ := mem_filter.mp e
  exact ⟨fun h => wa (eq.symm.trans (hp _ xi h)),fun h => wb (eq.symm.trans (hq _ xi h)),
    ap _ xi,aq _ xi⟩


omit [Fintype V] in
lemma Growth.prefix (h : Growth G p A X r) (m : ℕ) (le : m ≤ (X \ A).card) :
    ∃ I ⊆ X \ A, I.card = m ∧ Growth G p A (A ∪ I) r := by
  have cut (n : ℕ) (bd : n ≤ (X \ A).card) :
      ∃ I ⊆ X \ A, I.card = n ∧ ∀ x ∈ I, ∀ y ∈ X \ A, y ∉ I → r x ≤ r y := by
    induction n with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨J,u,j,q⟩ := ih (by omega)
      have t : ((X \ A) \ J).Nonempty := by
        rw [← card_pos,card_sdiff_of_subset u]
        omega
      obtain ⟨x,a,f⟩ := exists_min_image _ r t
      obtain ⟨xx,nx⟩ := mem_sdiff.mp a
      refine ⟨insert x J,insert_subset xx u,by rw [card_insert_of_notMem nx,j],?_⟩
      intro z e y g w
      have b : y ∉ J := fun h => w (mem_insert_of_mem h)
      rcases mem_insert.mp e with rfl|m
      · exact f _ (mem_sdiff.mpr ⟨g,b⟩)
      · exact q z m y g b
  obtain ⟨I,s,t,l⟩ := cut m le
  refine ⟨I,s,t,subset_union_left,?_⟩
  intro x g j
  have i := (mem_union.mp g).resolve_left j
  have e := h.added _ (mem_sdiff.mp (s i)).1 j
  refine e.imp_right fun t => t.trans (card_le_card (inter_subset_inter (Subset.refl _) ?_))
  intro y m
  obtain ⟨a,b⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨?_,b⟩
  by_cases v : y ∈ A
  · exact mem_union_left _ v
  by_cases w : y ∈ I
  · exact mem_union_right _ w
  exact (b.not_ge (l _ i y (mem_sdiff.mpr ⟨a,v⟩) w)).elim

theorem kernel_size (sym : Sym G) (th : Thin G k) (pos : 0 < k)
    (big : 24*k*2^p < 3^p) (ca : conn G A) (cb : conn G B) (d : Disjoint A B) :
    (kernel G p A B).card < 4*k := by
  by_contra! le
  obtain ⟨I,s,t,g⟩ := (grows G p A (reserve G p A B)).prefix (4*k) le
  exact no_large sym th pos big ca cb (basin_out d) g (grows G p B Aᶜ)
    (s.trans (kernel_sub G p A B)) t

end Cover.Voltage.Slabs
end

