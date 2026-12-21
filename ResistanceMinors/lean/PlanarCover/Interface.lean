module
public import PlanarCover.Torso
/-! Two successive cuts with orthogonal gradients off the first pole. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {R U C A B : Finset V} {k i : ℕ} {x y z v w : V}

def Clean (G : V → Finset V) := (∀ x, x ∉ G x) ∧ Sym G

structure Layout (G : V → Finset V) (A B R U C : Finset V) (k : ℕ) : Prop where
  sc : Clean G
  thin : Thin G k
  ca : conn G A
  cb : conn G B
  nb : B.Nonempty
  ar : Disjoint A R
  au : Disjoint A U
  ur : Disjoint U R
  all : ∀ x, x ∈ A ∨ x ∈ R ∨ x ∈ U
  marked : ∀ x ∈ R, x ∉ B → adj G A x
  quiet : ∀ x ∈ U, ¬adj G A x
  pk : Peak (torso G R U) R B C

def bank (G : V → Finset V) (R U C : Finset V) (i : ℕ) :=
  stage (torso G R U) R C i
def rest (G : V → Finset V) (R U C : Finset V) (i : ℕ) := R \ bank G R U C i
def pole (G : V → Finset V) (A R U C : Finset V) (i : ℕ) :=
  liftSide G U (A ∪ rest G R U C i) (bank G R U C i)
def shore (G : V → Finset V) (R U C : Finset V) (i : ℕ) :=
  liftSide G U (bank G R U C i) (rest G R U C i)
def showsAt (G : V → Finset V) (R U : Finset V) (x z : V) :=
  z ∈ R ∧ (x = z ∨ x ∈ U ∧ hits G U x z)

theorem get_layout [Fintype V] (sc : Clean G) (th : Thin G k)
    (ca : conn G A) (cb : conn G B) (nb : B.Nonempty) (d : Disjoint A B) :
    ∃ R U C, Layout G A B R U C k := by
  classical
  let R := B ∪ univ.filter (fun x => x ∉ A ∧ adj G A x)
  let U := (A ∪ R)ᶜ
  obtain ⟨C,u⟩ := peak (t_root cb (show B ⊆ R from subset_union_left) U) subset_union_left
  refine ⟨R,U,C,sc,th,ca,cb,nb,?_,?_,?_,?_,?_,?_,u⟩
  · exact disjoint_union_right.mpr ⟨d,disjoint_left.mpr fun _ h e => (mem_filter.mp e).2.1 h⟩
  · exact disjoint_left.mpr fun _ h e => mem_compl.mp e (mem_union_left _ h)
  · exact disjoint_left.mpr fun _ h e => mem_compl.mp h (mem_union_right _ e)
  · intro x
    simp only [U,mem_compl,mem_union]
    tauto
  · intro x h t
    exact (mem_filter.mp ((mem_union.mp h).resolve_left t)).2.2
  · intro x h e
    have nx := mem_compl.mp h
    exact nx (mem_union_right _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,fun z => nx (mem_union_left _ z),e⟩)))

namespace Layout
variable (L : Layout G A B R U C k)
include L

lemma root (i : ℕ) : B ⊆ bank G R U C i := L.pk.base.trans (start ..)
lemma inside (i : ℕ) : bank G R U C i ⊆ R := stage_sub _ L.pk.inc _
lemma root_count : (front (torso G R U) R C).card ≤ k :=
  front_count L.thin L.ca L.pk.inc L.ar L.au L.ur L.pk.con
    (fun _ h n => L.marked _ h (fun m => n (L.pk.base m)))

lemma few (le : i ≤ 4) : (bank G R U C i \ B).card ≤ (3+i)*k :=
  (L.pk.marked le).trans (Nat.mul_le_mul_left _ L.root_count)

omit L in
lemma safe (i : ℕ) : A ⊆ pole G A R U C i :=
  subset_union_left.trans (into _ _ _ _)
lemma safe' (i : ℕ) : B ⊆ shore G R U C i :=
  (L.root i).trans (into _ _ _ _)

lemma outer (i : ℕ) : conn G (pole G A R U C i) := by
  apply lift_direct
  refine grow G A _ L.ca fun x h => L.marked _ (mem_sdiff.mp h).1 ?_
  exact fun t => (mem_sdiff.mp h).2 (L.root i t)

lemma inner (lo : 1 ≤ i) (hi : i ≤ 2) : conn G (shore G R U C (i+1)) := by
  refine lift_conn (stage_conn L.pk.con R _) ?_
  rintro z uz x hx y hy ne zx zy ⟨v,hv,zv⟩
  obtain ⟨vr,vn⟩ := mem_sdiff.mp hv
  have xr := L.inside _ hx
  have yr := L.inside _ hy
  refine L.pk.no_triangle (t_sym L.sc.2 _ _) (t_nl _ _ _) lo hi hx vr vn
    (t_clique xr vr (by rintro rfl; contradiction) uz zx zv) yr
    (t_clique xr yr ne uz zx zy) (t_clique vr yr ?_ uz zv zy)
  rintro rfl
  contradiction

lemma active [Fintype V] {b : V} (hb : b ∈ B) (bx : x ∈ cell G univ b) (xu : x ∈ U) : ∃ z ∈ R, hits G U x z := by
  by_contra! n
  have c : cell G univ b ⊆ cell G U x := by
    refine closed_reach L.sc.2 (cell_conn _ _ _) (cell_mem _ xu) bx ?_
    intro u h v e _
    rcases L.all v with g|g|g
    · exact (L.quiet _ (cell_sub _ _ _ h) ⟨_,g,(L.sc.2 _ _).mp e⟩).elim
    · exact (n _ g ⟨_,h,e⟩).elim
    · have w := cell_mem G g
      rwa [← cell_edge (cell_sub _ _ _ h) g e,← cell_eq h] at w
  exact disjoint_left.mp L.ur (cell_sub _ _ _ (c (cell_mem _ (mem_univ b)))) (L.pk.inc (L.pk.base hb))

lemma exists_visible [Fintype V] {b : V} (hb : b ∈ B) (bx : x ∈ cell G univ b) (na : x ∉ A) : ∃ z, showsAt G R U x z := by
  rcases (L.all x).resolve_left na with t|t
  · exact ⟨x,t,.inl rfl⟩
  obtain ⟨z,g,h⟩ := L.active hb bx t
  exact ⟨z,g,.inr ⟨t,h⟩⟩

lemma hidden (x : V) (za : z ∈ A) : ¬hits G U x z := by
  rintro ⟨y,h,e⟩
  exact L.quiet _ (cell_sub _ _ _ h) ⟨_,za,(L.sc.2 _ _).mp e⟩


lemma near (na : x ∉ A) :
    x ∈ shore G R U C i ↔ (∃ v, showsAt G R U x v) ∧
    (∀ v, showsAt G R U x v → v ∈ bank G R U C i) := by
  rcases (L.all x).resolve_left na with r|u
  · have n := disjoint_left.mp L.ur.symm r
    simp [shore,mem_lift,showsAt,r,n]
    grind
  · have n := disjoint_left.mp L.ur u
    have j := fun e => n (L.inside i e)
    simp only [shore,mem_lift,showsAt,u,true_and,show x ∉ bank G R U C i from j,false_or]
    constructor
    · rintro ⟨⟨v,hv,g⟩,d⟩
      refine ⟨⟨v,L.inside _ hv,.inr g⟩,?_⟩
      rintro z ⟨zr,e|e⟩
      · subst z; contradiction
      by_contra nx
      exact d ⟨_,mem_sdiff.mpr ⟨zr,nx⟩,e⟩
    · rintro ⟨⟨v,vr,e|e⟩,p⟩
      · subst v; contradiction
      refine ⟨⟨_,p _ ⟨vr,.inr e⟩,e⟩,?_⟩
      rintro ⟨w,hw,f⟩
      exact (mem_sdiff.mp hw).2 (p w ⟨(mem_sdiff.mp hw).1,.inr f⟩)

lemma far (na : x ∉ A) :
    x ∈ pole G A R U C i ↔ (∃ v, showsAt G R U x v) ∧
    (∀ v, showsAt G R U x v → v ∉ bank G R U C i) := by
  rcases (L.all x).resolve_left na with r|u
  · have n := disjoint_left.mp L.ur.symm r
    simp [pole,mem_lift,rest,showsAt,r,n,na]
    grind
  · have n := disjoint_left.mp L.ur u
    simp only [pole,mem_lift,showsAt,u,true_and,mem_union,rest,mem_sdiff,na,n,
      false_and,false_or]
    constructor
    · rintro ⟨⟨v,hv,g⟩,d⟩
      have h := (mem_union.mp hv).resolve_left (fun t => L.hidden _ t g)
      refine ⟨⟨v,(mem_sdiff.mp h).1,.inr g⟩,?_⟩
      rintro z ⟨zr,e|e⟩ b
      · subst z; contradiction
      exact d ⟨_,b,e⟩
    · rintro ⟨⟨v,vr,e|e⟩,p⟩
      · subst v; contradiction
      refine ⟨⟨v,mem_union_right _ (mem_sdiff.mpr ⟨vr,p _ ⟨vr,.inr e⟩⟩),e⟩,?_⟩
      rintro ⟨w,hw,f⟩
      exact p _ ⟨L.inside _ hw,.inr f⟩ hw

lemma disjoint (i : ℕ) : Disjoint (pole G A R U C i) (shore G R U C i) := by
  refine disjoint_left.mpr fun x a b => ?_
  have na : x ∉ A := by
    rcases mem_union.mp (through _ _ _ _ b) with h|h
    · exact disjoint_left.mp L.ar.symm (L.inside _ h)
    · exact disjoint_left.mp L.au.symm h
  obtain ⟨⟨v,g⟩,n⟩ := (L.far na).mp a
  exact n _ g (((L.near na).mp b).2 _ g)

lemma one_cell (j : showsAt G R U x z) (m : showsAt G R U x v) (ne : z ≠ v) :
    v ∈ torso G R U z := by
  rcases j with ⟨zr,e|⟨u,e⟩⟩ <;> rcases m with ⟨vr,f|⟨t,f⟩⟩
  · exact (ne (e.symm.trans f)).elim
  · exact (disjoint_left.mp L.ur t (e.symm ▸ zr)).elim
  · exact (disjoint_left.mp L.ur u (f.symm ▸ vr)).elim
  · exact t_clique zr vr ne u e f

lemma incident (xy : y ∈ G x) (j : showsAt G R U x z)
    (m : showsAt G R U y v) (ne : z ≠ v) : v ∈ torso G R U z := by
  rcases j with ⟨zr,rfl|⟨u,e⟩⟩ <;> rcases m with ⟨vr,rfl|⟨t,f⟩⟩
  · exact t_edge zr vr ne xy
  · exact t_clique zr vr ne t (hits_edge t ((L.sc.2 _ _).mp xy)) f
  · exact t_clique zr vr ne u e (hits_edge u xy)
  · unfold hits at f
    rw [← cell_edge u t xy] at f
    exact t_clique zr vr ne u e f


omit L in
lemma inherit (u : x ∈ U) (e : y ∈ G x) (s : showsAt G R U y v) :
    showsAt G R U x v := by
  rcases s with ⟨r,rfl|⟨t,g⟩⟩
  · exact ⟨r,.inr ⟨u,hits_edge u e⟩⟩
  · unfold hits at g
    rw [← cell_edge u t e] at g
    exact ⟨r,.inr ⟨u,g⟩⟩

lemma restricted (n : x ∉ A) (m : y ∉ A) (e : y ∈ G x)
    (b : x ∈ shore G R U C i) (a : y ∈ pole G A R U C i) :
    x ∈ bank G R U C i ∧ y ∈ rest G R U C i := by
  obtain ⟨⟨v,g⟩,p⟩ := (L.near n).mp b
  obtain ⟨⟨z,f⟩,q⟩ := (L.far m).mp a
  have xr := ((L.all _).resolve_left n).resolve_right (fun u => q _ f (p _ (inherit u e f)))
  have yr := ((L.all _).resolve_left m).resolve_right (fun u =>
    q _ (inherit u ((L.sc.2 _ _).mp e) g) (p _ g))
  exact ⟨p _ ⟨xr,.inl rfl⟩,mem_sdiff.mpr ⟨yr,q _ ⟨yr,.inl rfl⟩⟩⟩

lemma overlap_drops [Fintype V] {b : V} (hb : b ∈ B) (bx : x ∈ cell G univ b)
    (by' : y ∈ cell G univ b) (n : x ∉ A) (m : y ∉ A) (e : y ∈ G x) :
    (x ∈ pole G A R U C 2 ∧ y ∈ pole G A R U C 2) ∨
    (x ∈ shore G R U C 3 ∧ y ∈ shore G R U C 3) := by
  have step {u v} (bu : u ∈ cell G univ b) (bv : v ∈ cell G univ b) (g : v ∈ G u) (nu : u ∉ A) (nv : v ∉ A)
      (h : u ∉ pole G A R U C 2) : u ∈ shore G R U C 3 ∧ v ∈ shore G R U C 3 := by
    rw [L.far nu] at h
    obtain ⟨w,j,hw⟩ := not_forall_not.mp (by
      intro e
      exact h ⟨L.exists_visible hb bu nu,fun z s k => e z ⟨s,k⟩⟩ :
      ¬∀ w, ¬(showsAt G R U u w ∧ w ∈ bank G R U C 2))
    refine ⟨(L.near nu).mpr ⟨L.exists_visible hb bu nu,?_⟩,(L.near nv).mpr ⟨L.exists_visible hb bv nv,?_⟩⟩
    · intro z a
      by_cases ne : w = z
      · subst z; exact later _ _ _ 2 hw
      exact touch_next hw a.1 (L.one_cell j a ne)
    · intro z a
      by_cases ne : w = z
      · subst z; exact later _ _ _ 2 hw
      exact touch_next hw a.1 (L.incident g j a ne)
  by_cases h : x ∈ pole G A R U C 2
  · by_cases t : y ∈ pole G A R U C 2
    · exact .inl ⟨h,t⟩
    exact .inr (step by' bx ((L.sc.2 _ _).mp e) m n t).symm
  · exact .inr (step bx by' e n m h)

lemma sparse (lo : 1 ≤ i) (hi : i ≤ 2)
    (n : x ∉ pole G A R U C (i+1)) (m : x ∉ shore G R U C (i+1)) :
    (G x ∩ pole G A R U C (i+1)).card ≤ 1 := by
  have na : x ∉ A := fun t => n (safe _ t)
  have u : x ∈ U := by
    rcases (L.all _).resolve_left na with r|r
    · by_cases h : x ∈ bank G R U C (i+1)
      · exact (m (into _ _ _ _ h)).elim
      · exact (n (into _ _ _ _ (mem_union_right _ (mem_sdiff.mpr ⟨r,h⟩)))).elim
    exact r
  by_cases out : (G x ∩ pole G A R U C (i+1)).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp out]
  obtain ⟨y,hy⟩ := out
  obtain ⟨xy,py⟩ := mem_inter.mp hy
  have ya : y ∉ A := fun t => L.quiet _ u ⟨y,t,(L.sc.2 _ _).mp xy⟩
  obtain ⟨w,g'⟩ := ((L.far ya).mp py).1
  have g := inherit u xy g'
  rw [L.far na] at n
  obtain ⟨v,h,j⟩ := not_forall_not.mp (by
    intro d
    exact n ⟨⟨w,g⟩,fun z t b => d _ ⟨t,b⟩⟩ :
    ¬∀ v, ¬(showsAt G R U x v ∧ v ∈ bank G R U C (i+1)))
  have check (y) (hy : y ∈ G x ∩ pole G A R U C (i+1)) :
      showsAt G R U x y ∧ y ∉ bank G R U C (i+1) := by
    obtain ⟨e,t⟩ := mem_inter.mp hy
    have a : y ∉ A := fun c => L.quiet _ u ⟨y,c,(L.sc.2 _ _).mp e⟩
    have yr : y ∈ R := ((L.all _).resolve_left a).resolve_right fun b =>
      ((L.far a).mp t).2 _ (inherit b ((L.sc.2 _ _).mp e) h) j
    exact ⟨⟨yr,.inr ⟨u,hits_edge u e⟩⟩,((L.far a).mp t).2 _ ⟨yr,.inl rfl⟩⟩
  refine card_le_one.mpr fun y e z f => ?_
  obtain ⟨a,b⟩ := check _ e
  obtain ⟨d,r⟩ := check _ f
  by_contra ne
  exact L.pk.no_triangle (t_sym L.sc.2 _ _) (t_nl _ _ _) lo hi j a.1 b
    (L.one_cell h a (by rintro rfl; contradiction)) d.1
    (L.one_cell h d (by rintro rfl; contradiction)) (L.one_cell a d ne)

end Layout
end Cover.Voltage.Slabs
end

