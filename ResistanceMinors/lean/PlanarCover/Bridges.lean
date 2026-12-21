module
public import PlanarCover.FrontEnergy
/-! Local separators supplied by the excluded minor. -/
@[expose] public section
namespace Cover.Voltage.Five
open Finset Sum
variable {V : Type} {G : V → Finset V} {A B C D Z W U : Finset V} {a b x : V}

abbrev Sym (G : V → Finset V) := ∀ x y, y ∈ G x ↔ x ∈ G y
def Touch (G : V → Finset V) (A B : Finset V) := ∃ x ∈ A, ∃ y ∈ B, y ∈ G x

lemma Touch.rev (h : Touch G A B) (sym : Sym G) : Touch G B A := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨y,hy,x,hx,(sym _ _).mp e⟩

lemma Touch.sub (h : Touch G A B) (ac : A ⊆ C) (bd : B ⊆ D) : Touch G C D := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,ac hx,y,bd hy,e⟩

structure Bridge (G : V → Finset V) (A B Z : Finset V) : Prop where
  con : conn G Z
  da : Disjoint Z A
  db : Disjoint Z B
  ta : Touch G A Z
  tb : Touch G B Z

lemma Bridge.sub (h : Bridge G A B Z) (ac : A ⊆ C) (zc : Disjoint Z C) :
    Bridge G C B Z := ⟨h.con,zc,h.db,h.ta.sub ac Subset.rfl,h.tb⟩

lemma Bridge.point (xa : x ∉ A) (xb : x ∉ B) (ax : adj G A x) (bx : adj G B x) :
    Bridge G A B {x} := by
  obtain ⟨u,hu,e⟩ := ax
  obtain ⟨v,hv,f⟩ := bx
  exact ⟨one G x,by simpa using xa,by simpa using xb,⟨u,hu,x,mem_singleton_self _,e⟩,
    ⟨v,hv,x,mem_singleton_self _,f⟩⟩

lemma no_three (sym : Sym G) (ex : Excludes G 3) (ca : conn G A) (cb : conn G B)
    (ab : Disjoint A B) (p : Bridge G A B Z) (q : Bridge G A B W)
    (r : Bridge G A B U) (zw : Disjoint Z W) (zu : Disjoint Z U) (wu : Disjoint W U) :
    False := by
  let L : Bool → Finset V := fun i => if i then B else A
  let R (i : Fin 3) := if i = 0 then Z else if i = 1 then W else U
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have br (i : Fin 3) : Bridge G A B (R i) := by
    rcases three i with rfl|rfl|rfl
    · exact p
    · exact q
    · exact r
  have sep (i j : Fin 3) (ne : i ≠ j) : Disjoint (R i) (R j) := by
    rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact zw | exact zw.symm | exact zu | exact zu.symm | exact wu | exact wu.symm
  have away (i e) : Disjoint (R e) (L i) := by
    cases i
    · exact (br e).da
    · exact (br e).db
  have links (i e) : Touch G (L i) (R e) := by
    cases i
    · exact (br e).ta
    · exact (br e).tb
  let S : Poles 3 → V → Prop := Sum.elim (fun i x => x ∈ L i) (fun e x => x ∈ R e)
  apply ex
  refine ⟨S,?_,?_,?_,?_⟩
  · rintro (i|e)
    · obtain ⟨a,ha,_⟩ := links i 0
      exact ⟨a,ha⟩
    · obtain ⟨_,_,x,hx,_⟩ := links true e
      exact ⟨x,hx⟩
  · rintro (i|e)
    · cases i
      · exact ca
      · exact cb
    · exact (br e).con
  · rintro (i|e) (j|f) x hx hy
    · cases i <;> cases j
      · rfl
      · exact (disjoint_left.mp ab hx hy).elim
      · exact (disjoint_left.mp ab hy hx).elim
      · rfl
    · exact (disjoint_left.mp (away i f) hy hx).elim
    · exact (disjoint_left.mp (away j e) hx hy).elim
    · exact congrArg inr (by by_contra ne; exact disjoint_left.mp (sep e f ne) hx hy)
  · rintro (i|e) (j|f) he
    · simp [bip,Links.nb] at he
    · obtain ⟨a,ha,b,hb,ev⟩ := links i f
      exact ⟨a,b,ha,hb,ev⟩
    · obtain ⟨a,ha,b,hb,ev⟩ := links j e
      exact ⟨b,a,hb,ha,(sym _ _).mp ev⟩
    · simp [bip,Links.nb] at he

variable [DecidableEq V]

lemma join (ca : conn G A) (cb : conn G B) (t : Touch G A B) : conn G (A ∪ B) := by
  obtain ⟨a,ha,b,hb,e⟩ := t
  intro c h x y hx hy
  have eq (v) (hv : v ∈ A ∪ B) : c v = c b := by
    rcases mem_union.mp hv with h₁|h₁
    · exact (ca c (fun i j hi hj => h i j (mem_union_left _ hi) (mem_union_left _ hj))
        v a h₁ ha).trans (h a b (mem_union_left _ ha) (mem_union_right _ hb) e)
    · exact cb c (fun i j hi hj => h i j (mem_union_right _ hi) (mem_union_right _ hj))
        v b h₁ hb
  exact (eq x hx).trans (eq y hy).symm


variable [Fintype V]
lemma hull (P : V → Prop) (ca : conn G A) (pa : ∀ x ∈ A, P x) :
    ∃ C, A ⊆ C ∧ conn G C ∧ (∀ x ∈ C, P x) ∧
      ∀ x, adj G C x → P x → x ∈ C := by
  classical
  let F := univ.filter (fun C => A ⊆ C ∧ conn G C ∧ ∀ x ∈ C, P x)
  have i : A ∈ F := mem_filter.mpr ⟨mem_univ _,Subset.rfl,ca,pa⟩
  obtain ⟨C,h,m⟩ := exists_max_image F Finset.card ⟨A,i⟩
  obtain ⟨_,s,c,p⟩ := mem_filter.mp h
  refine ⟨C,s,c,p,?_⟩
  intro x e px
  by_contra nx
  have t : C ∪ {x} ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,s.trans subset_union_left,
      grow G C {x} c (by simpa using e),?_⟩
    intro y hy
    rcases mem_union.mp hy with w|w
    · exact p _ w
    · rwa [mem_singleton.mp w]
  have hlt := m _ t
  simp [card_insert_of_notMem nx] at hlt

/-- The component after deleting a vertex contains a neighbour of that vertex. -/
lemma tail (sym : Sym G) (ca : conn G A) (cb : conn G B) (nb : B.Nonempty)
    (ba : B ⊆ A) (xa : x ∈ A) (xb : x ∉ B) :
    ∃ W, B ⊆ W ∧ W ⊆ A ∧ x ∉ W ∧ conn G W ∧ adj G W x := by
  obtain ⟨W,bw,cw,hw,m⟩ := hull (fun y => y ∈ A ∧ y ≠ x) cb
    (fun y hy => ⟨ba hy,by rintro rfl; exact xb hy⟩)
  have xw : x ∉ W := fun h => (hw _ h).2 rfl
  refine ⟨W,bw,fun _ hy => (hw _ hy).1,xw,cw,?_⟩
  by_contra nx
  let c (v : V) := decide (v ∈ W)
  have step (u v : V) (hu : u ∈ W) (hv : v ∈ A) (e : v ∈ G u) : v ∈ W :=
    m v ⟨u,hu,e⟩ ⟨hv,by rintro rfl; exact nx ⟨u,hu,e⟩⟩
  obtain ⟨b,hb⟩ := nb
  have eq := ca c (fun u v hu hv e =>
    decide_eq_decide.mpr (show u ∈ W ↔ v ∈ W from
      ⟨fun w => step _ _ w hv e,fun w => step _ _ w hu ((sym _ _).mp e)⟩))
    b x (ba hb) xa
  simp [c,xw,bw hb] at eq

lemma endPiece (sym : Sym G) (ca : conn G A) (xa : x ∈ A) (ya : a ∈ A) (ne : x ≠ a) :
    ∃ W, a ∈ W ∧ W ⊆ A ∧ x ∉ W ∧ conn G W ∧ adj G W x := by
  simpa using tail sym ca (one G a) (singleton_nonempty _) (by simpa using ya) xa
    (by simpa using ne)

structure Reach (G : V → Finset V) (U : Finset V) (a : V) (B C : Finset V) : Prop where
  start : a ∈ C
  con : conn G C
  inside : ∀ x ∈ C, x = a ∨ x ∈ U ∧ ¬adj G B x
  endpt : ∀ x ∈ U, x ∉ C → adj G C x → adj G B x

lemma reach (G : V → Finset V) (U : Finset V) (a : V) (B : Finset V) :
    ∃ C, Reach G U a B C := by
  obtain ⟨C,s,c,p,m⟩ := hull (fun x => x = a ∨ x ∈ U ∧ ¬adj G B x) (one G a)
    (by simp)
  exact ⟨C,s (mem_singleton_self _),c,p, fun x hx nx e => by
    by_contra n; exact nx (m x e (.inr ⟨hx,n⟩))⟩

omit [Fintype V] [DecidableEq V] in
lemma Reach.cut (r : Reach G U a B C) (sym : Sym G) (au : a ∉ U)
    {H : Finset V} (hb : H ⊆ B) {x y : V} (e : y ∈ G x)
    (h : active U {a} H x y) (hx : x ∈ C) (hy : y ∉ C) :
    y ∈ U ∧ adj G C y ∧ adj G B y := by
  have yu : y ∈ U := by
    rcases h with ⟨xu,yu|ya|yh⟩|⟨yu,_⟩
    · exact yu
    · exact False.elim (hy (by rw [mem_singleton.mp ya]; exact r.start))
    · rcases r.inside _ hx with rfl|z
      · contradiction
      · exact (z.2 ⟨y,hb yh,(sym _ _).mp e⟩).elim
    · exact yu
  exact ⟨yu,⟨x,hx,e⟩,r.endpt y yu hy ⟨x,hx,e⟩⟩


omit [Fintype V] [DecidableEq V] in
lemma Reach.away (r : Reach G U a B C) (az : a ∉ Z) (uz : Disjoint U Z) : Disjoint C Z := by
  refine disjoint_left.mpr fun x hx hz => ?_
  rcases r.inside _ hx with rfl|h
  · exact az hz
  · exact disjoint_left.mp uz h.1 hz

omit [Fintype V] [DecidableEq V] in
lemma Reach.lift (r : Reach G U a B C) (h : Bridge G {a} B Z) (zu : Disjoint Z U) :
    Bridge G C B Z :=
  h.sub (by simpa using r.start) (r.away (by simpa using h.da) zu.symm).symm

def Exit (G : V → Finset V) (U C : Finset V) (y : V) :=
  y ∈ U ∧ y ∉ C ∧ adj G C y

omit [Fintype V] [DecidableEq V] in
lemma Reach.exit (r : Reach G U a B C) (ub : Disjoint U B) (h : Exit G U C x) :
    Bridge G C B {x} :=
  Bridge.point h.2.1 (disjoint_left.mp ub h.1) h.2.2 (r.endpt _ h.1 h.2.1 h.2.2)

lemma Reach.zero (r : Reach G U a B C) (sym : Sym G) (au : a ∉ U) (ab : a ∉ B)
    (ub : Disjoint U B) {H : Finset V} (hb : H ⊆ B)
    (h : ∀ x, ¬ Exit G U C x) : Trial G U {a} H 0 := by
  let f (x : V) := if x ∈ C then (1:ℚ) else 0
  refine ⟨f,fun x => by unfold f; split <;> simp, by simp [f,r.start],
    fun x hx => by simp [f,disjoint_left.mp (r.away ab ub).symm (hb hx)],?_⟩
  have step (x y) (e : y ∈ G x) (t : active U {a} H x y) (u : x ∈ C) : y ∈ C := by
    by_contra v
    obtain ⟨j,k,_⟩ := r.cut sym au hb e t u v
    exact h y ⟨j,v,k⟩
  unfold total
  refine le_of_eq (sum_eq_zero fun x _ => sum_eq_zero fun y e => ?_)
  unfold bill
  split
  · rename_i t
    have eq : x ∈ C ↔ y ∈ C := ⟨step _ _ e t,
      step _ _ ((sym _ _).mp e) ((symm_active ..).mp t)⟩
    simp [f,eq]
  · rfl

lemma blocked (sym : Sym G) (ex : Excludes G 3)
    (au : a ∉ U) (ab : a ∉ B) (ub : Disjoint U B) (cb : conn G B)
    (p : Bridge G {a} B Z) (zu : Disjoint Z U)
    (q : Bridge G {a} B W) (wu : Disjoint W U)
    (zw : Disjoint Z W) : Trial G U {a} B 0 := by
  obtain ⟨C,r⟩ := reach G U a B
  refine r.zero sym au ab ub Subset.rfl fun x e => ?_
  exact no_three sym ex r.con cb (r.away ab ub) (r.lift p zu) (r.lift q wu)
    (r.exit ub e) zw (by simpa using disjoint_left.mp zu.symm e.1)
    (by simpa using disjoint_left.mp wu.symm e.1)

end Cover.Voltage.Five
