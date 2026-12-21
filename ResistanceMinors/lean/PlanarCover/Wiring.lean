module
public import PlanarCover.Detour
/-! Direct contacts on two fronts and the remaining free energy. -/
@[expose] public section
namespace Cover.Voltage.Five
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {A B F H Z U : Finset V} {x y p q r s : V}

structure Side (G : V → Finset V) (A F : Finset V) : Prop where
  con : conn G A
  rim : Rim G A ∅ F
  sub : F ⊆ A
  size : F.card ≤ 2

omit [Fintype V] in
lemma Side.eq (i : Side G A F) (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) :
    F = {x,y} := by
  exact (eq_of_subset_of_card_le (show ({x,y} : Finset V) ⊆ F from
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
    (by simpa [ne] using i.size)).symm

omit [Fintype V] [DecidableEq V] in
lemma Side.contact (i : Side G A F) (dis : Disjoint A B)
    (hx : x ∈ A) (hy : y ∈ B) (e : y ∈ G x) : x ∈ F :=
  i.rim _ hx _ e (disjoint_left.mp dis.symm hy) (notMem_empty _)

lemma via (sym : Sym G) (ca : conn G A) (dis : Disjoint A B)
    (xa : x ∈ A) (pa : p ∈ A) (ne : x ≠ p) (yb : y ∈ B) (e : y ∈ G p) :
    ∃ Z, Z ⊆ A ∧ Bridge G {x} B Z := by
  obtain ⟨W,pw,wa,xw,cw,aw⟩ := endPiece sym ca xa pa ne
  obtain ⟨t,ht,et⟩ := aw
  exact ⟨W,wa,cw,by simpa using xw,dis.mono_left wa,
    ⟨x,mem_singleton_self _,t,ht,(sym _ _).mp et⟩,
    ⟨y,yb,p,pw,(sym _ _).mp e⟩⟩

lemma via_point (sym : Sym G) (ca : conn G A) (xa : x ∈ A)
    (pa : p ∈ A) (ne : x ≠ p) (ya : y ∉ A) (e : y ∈ G p) :
    ∃ Z, Z ⊆ A ∧ Bridge G {x} {y} Z :=
  via sym ca (by simpa using ya) xa pa ne (mem_singleton_self _) e

omit [Fintype V] [DecidableEq V] in
lemma Bridge.swap (p : Bridge G A B Z) : Bridge G B A Z :=
  ⟨p.con,p.db,p.da,p.tb,p.ta⟩

lemma exterior (i : Z ⊆ A) : Disjoint Z (A ∪ B)ᶜ := by
  exact disjoint_left.mpr fun _ h k => mem_compl.mp k (mem_union_left _ (i h))

lemma exterior' (i : Z ⊆ B) : Disjoint Z (A ∪ B)ᶜ := by
  exact disjoint_left.mpr fun _ h k => mem_compl.mp k (mem_union_right _ (i h))

lemma row (sym : Sym G) (ex : Excludes G 3) (i : Side G A F) (j : Side G B H)
    (dis : Disjoint A B) (xa : x ∈ A) (pa : p ∈ A) (ne : x ≠ p)
    (yb : y ∈ B) (e : y ∈ G p) : Trial G (A ∪ B)ᶜ {x} H 3 := by
  obtain ⟨Z,w,b⟩ := via sym i.con dis xa pa ne yb e
  refine (detour sym ex (fun h => mem_compl.mp h (mem_union_left _ xa))
    (disjoint_left.mp dis xa) (exterior' Subset.rfl).symm j.con b (exterior w) j.sub).weaken ?_
  have : (H.card:ℚ) ≤ 2 := by exact_mod_cast j.size
  linarith

lemma alt (sym : Sym G) (ex : Excludes G 3) (ca : conn G A) (dis : Disjoint A B)
    (xa : x ∈ A) (pa : p ∈ A) (ne : x ≠ p) (yb : y ∈ B) (e : y ∈ G p) :
    Trial G (A ∪ B)ᶜ {x} {y} 2 := by
  obtain ⟨Z,w,b⟩ := via_point sym ca xa pa ne (disjoint_left.mp dis.symm yb) e
  exact single sym ex _ x y Z (fun h => mem_compl.mp h (mem_union_left _ xa))
    (fun h => mem_compl.mp h (mem_union_right _ yb))
    (by rintro rfl; exact disjoint_left.mp dis xa yb) b (exterior w)

lemma cross (sym : Sym G) (ex : Excludes G 3) (ca : conn G A) (cb : conn G B)
    (dis : Disjoint A B) (xa : x ∈ A) (pa : p ∈ A) (ne : x ≠ p)
    (yb : y ∈ B) (qb : q ∈ B) (ne' : y ≠ q) (e : y ∈ G p) (f : q ∈ G x) :
    Trial G (A ∪ B)ᶜ {x} {y} 0 := by
  obtain ⟨Z,w,b⟩ := via_point sym ca xa pa ne (disjoint_left.mp dis.symm yb) e
  obtain ⟨W,v,c⟩ := via_point sym cb yb qb ne' (disjoint_left.mp dis xa) ((sym _ _).mp f)
  exact blocked sym ex (fun h => mem_compl.mp h (mem_union_left _ xa))
    (by simpa using (show x ≠ y by rintro rfl; exact disjoint_left.mp dis xa yb))
    (exterior' (by simpa using yb)).symm (one G y) b (exterior w)
    c.swap (exterior' v) (dis.mono w v)


lemma direct (sym : Sym G) (P S Q T : Finset V)
    (cover : ∀ u ∈ A, ∀ v ∈ B, v ∈ G u → u ∈ P ∧ v ∈ S ∨ u ∈ Q ∧ v ∈ T) :
    total G (tag A B) ≤ 2*(P.card:ℚ)*S.card + 2*(Q.card:ℚ)*T.card := by
  refine le_trans ?_ (add_le_add (contact_sum G P S) (contact_sum G Q T))
  unfold total
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v e => ?_
  have uv := fun au bv => cover u au v bv e
  have vu := fun av bu => cover v av u bu ((sym _ _).mp e)
  unfold tag
  split_ifs <;> grind

lemma two_rows (sym : Sym G) (i : Side G A F) (dis : Disjoint A B)
    (fp : F = {p,q}) (S T : Finset V)
    (le : ∀ y ∈ B, y ∈ G p → y ∈ S)
    (ri : ∀ y ∈ B, y ∈ G q → y ∈ T) :
    total G (tag A B) ≤ 2*(S.card:ℚ)+2*T.card := by
  have e : ∀ u ∈ A, ∀ v ∈ B, v ∈ G u →
      u ∈ ({p} : Finset V) ∧ v ∈ S ∨ u ∈ ({q} : Finset V) ∧ v ∈ T := by
    intro u hu v hv ev
    have hf := i.contact dis hu hv ev
    rw [fp,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl
    · exact .inl ⟨mem_singleton_self _,le v hv ev⟩
    · exact .inr ⟨mem_singleton_self _,ri v hv ev⟩
  simpa using direct sym {p} S {q} T e

lemma three_edges (sym : Sym G) (ex : Excludes G 3)
    (i : Side G A F) (j : Side G B H) (dis : Disjoint A B)
    (pa : p ∈ F) (qa : q ∈ F) (pq : p ≠ q) (rb : r ∈ H) (sb : s ∈ H) (rs : r ≠ s)
    (pr : r ∈ G p) (ps : s ∈ G p) (qr : r ∈ G q) :
    BudgetOn G A B 10 := by
  have fp := i.eq pa qa pq
  have hr := j.eq rb sb rs
  have ap := i.sub pa
  have aq := i.sub qa
  have br := j.sub rb
  have bs := j.sub sb
  have t1 := cross sym ex i.con j.con dis ap aq pq br bs rs qr ps
  have t4 := cross sym ex i.con j.con dis aq ap pq.symm bs br rs.symm ps qr
  have left (v) (hv : v ∈ B) (ev : v ∈ G p) : v ∈ H :=
    j.contact dis.symm hv ap ((sym _ _).mp ev)
  have right (v) (hv : v ∈ B) (ev : v ∈ G q) : v ∈ H :=
    j.contact dis.symm hv aq ((sym _ _).mp ev)
  have size : (H.card : ℚ) ≤ 2 := by exact_mod_cast j.size
  by_cases qs : s ∈ G q
  · have t2 := cross sym ex i.con j.con dis ap aq pq bs br rs.symm qs pr
    have t3 := cross sym ex i.con j.con dis aq ap pq.symm br bs rs pr qs
    have t := (t1.swap.pair t2.swap).swap.pair (t3.swap.pair t4.swap).swap
    rw [← fp,← hr] at t
    exact BudgetOn.ofTrial G sym dis i.rim j.rim t
      (by linarith only [two_rows sym i dis fp H H left right,size])
  · have t2 : Trial G (A ∪ B)ᶜ {p} {s} 2 := by
      rw [union_comm]
      exact (alt sym ex j.con dis.symm bs br rs.symm ap ((sym _ _).mp pr)).swap
    have t3 := alt sym ex i.con dis aq ap pq.symm br pr
    have t := (t1.swap.pair t2.swap).swap.pair (t3.swap.pair t4.swap).swap
    rw [← fp,← hr] at t
    have c := two_rows sym i dis fp H {r} left (by
      intro v hv ev
      have h := right v hv ev
      rw [hr,mem_insert,mem_singleton] at h
      exact mem_singleton.mpr (h.resolve_right (by rintro rfl; contradiction)))
    simp only [card_singleton,Nat.cast_one] at c
    exact BudgetOn.ofTrial G sym dis i.rim j.rim t (by linarith only [c,size])


omit [Fintype V] [DecidableEq V] in
def Sources (G : V → Finset V) (A B : Finset V) :=
  ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ (∃ r ∈ B, r ∈ G p) ∧ (∃ s ∈ B, s ∈ G q)

lemma two_sources (sym : Sym G) (ex : Excludes G 3)
    (i : Side G A F) (j : Side G B H) (dis : Disjoint A B) (h : Sources G A B) :
    BudgetOn G A B 10 := by
  obtain ⟨p,ap,q,aq,pq,⟨r,br,pr⟩,s,bs,qs⟩ := h
  have pa := i.contact dis ap br pr
  have qa := i.contact dis aq bs qs
  have fp := i.eq pa qa pq
  by_contra bad
  have unique (x y v w) (ax : x ∈ F) (ay : y ∈ F) (xy : x ≠ y)
      (bv : v ∈ B) (bw : w ∈ B) (xv : v ∈ G x) (yw : w ∈ G y) :
      ∀ z ∈ B, z ∈ G x → z ∈ ({v} : Finset V) := by
    intro z bz xz
    apply mem_singleton.mpr
    by_contra ne
    have vz := j.contact dis.symm bz (i.sub ax) ((sym _ _).mp xz)
    have vv := j.contact dis.symm bv (i.sub ax) ((sym _ _).mp xv)
    have vw := j.contact dis.symm bw (i.sub ay) ((sym _ _).mp yw)
    rw [j.eq vz vv ne,mem_insert,mem_singleton] at vw
    rcases vw with rfl|rfl
    · exact bad (three_edges sym ex i j dis ax ay xy vz vv ne xz xv yw)
    · exact bad (three_edges sym ex i j dis ax ay xy vv vz (Ne.symm ne) xv xz yw)
  have c := two_rows sym i dis fp {r} {s}
    (unique _ _ _ _ pa qa pq br bs pr qs) (unique _ _ _ _ qa pa pq.symm bs br qs pr)
  simp only [card_singleton,Nat.cast_one] at c
  have t := (row sym ex i j dis ap aq pq bs qs).pair (row sym ex i j dis aq ap pq.symm br pr)
  rw [← fp] at t
  exact bad (BudgetOn.ofTrial G sym dis i.rim j.rim t (by linarith only [c]))

lemma few (sym : Sym G) (ha : ¬ Sources G A B) (hb : ¬ Sources G B A) :
    total G (tag A B) ≤ 2 := by
  classical
  let D (S T : Finset V) := S.filter (fun x => ∃ y ∈ T, y ∈ G x)
  have h (S T : Finset V) (hu : ¬ Sources G S T) : (D S T).card ≤ 1 := by
    refine card_le_one.mpr fun u e v f => ?_
    obtain ⟨su,eu⟩ := mem_filter.mp e
    obtain ⟨sv,ev⟩ := mem_filter.mp f
    by_contra ne
    exact hu ⟨u,su,v,sv,ne,eu,ev⟩
  have c := direct (A := A) (B := B) sym (D A B) (D B A) ∅ ∅ (fun u hu v hv ev =>
    .inl ⟨mem_filter.mpr ⟨hu,v,hv,ev⟩,mem_filter.mpr ⟨hv,u,hu,(sym _ _).mp ev⟩⟩)
  have ca : ((D A B).card:ℚ) ≤ 1 := by exact_mod_cast h A B ha
  have cb : ((D B A).card:ℚ) ≤ 1 := by exact_mod_cast h B A hb
  simpa using c.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ca
    (by norm_num : (0:ℚ) ≤ 2)) cb (by positivity) (by norm_num)) le_rfl)

theorem wired_five (sc : SimpleConnected G) (ex : Excludes G 3)
    (i : Side G A F) (j : Side G B H) (nb : B.Nonempty) (dis : Disjoint A B) :
    BudgetOn G A B 10 := by
  by_cases h : Sources G A B
  · exact two_sources sc.2.1 ex i j dis h
  by_cases h' : Sources G B A
  · exact (two_sources sc.2.1 ex j i dis.symm h').swap
  obtain ⟨f,fa,fb,le⟩ := wired G sc (thin_of_excludes sc.2.1 ex) A B F H i.con j.con nb dis
    (fun x hx y e ny _ => i.rim x hx y e ny (notMem_empty _))
    (fun x hx y e ny _ => j.rim x hx y e ny (notMem_empty _)) i.size j.size
  refine ⟨f,fa,fb,?_⟩
  have eq : total G (free A B f) = E G f - total G (tag A B) := by
    simp only [total,E,free,sum_sub_distrib]
  norm_num at le
  linarith only [le,eq,few sc.2.1 h h']

end Cover.Voltage.Five
