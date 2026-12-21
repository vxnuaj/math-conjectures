module
public import PlanarCover.Activate
/-! A boundary argument charging only marks of high torso degree. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G H : V → Finset V}
variable {R B C P Q M : Finset V} {x y z : V} {i k : ℕ}

structure Wide (H : V → Finset V) (R B C M : Finset V) : Prop where
  base : B ⊆ C
  inc : C ⊆ R
  con : conn H C
  small : (C ∩ M).card ≤ 3*(front H R C).card
  best : ∀ D, B ⊆ D → D ⊆ R → conn H D → (D ∩ M).card ≤ 3*(front H R D).card →
      (front H R D).card ≤ (front H R C).card

lemma wide [Fintype V] (cb : conn H B) (br : B ⊆ R) (bm : Disjoint B M) : ∃ C, Wide H R B C M := by
  classical
  let W := univ.filter fun D => B ⊆ D ∧ D ⊆ R ∧ conn H D ∧
    (D ∩ M).card ≤ 3*(front H R D).card
  have b : B ∈ W := mem_filter.mpr ⟨mem_univ _,Subset.rfl,br,cb,by simp [disjoint_iff_inter_eq_empty.mp bm]⟩
  obtain ⟨D,hd,m⟩ := exists_max_image W (fun D => (front H R D).card) ⟨B,b⟩
  obtain ⟨_,i,j,c,l⟩ := mem_filter.mp hd
  exact ⟨D,i,j,c,l,fun S a d p s => m S (mem_filter.mpr ⟨mem_univ _,a,d,p,s⟩)⟩

lemma Wide.fresh (pk : Wide H R B C M)
    (p : P ⊆ R) (cp : conn H (C ∪ P)) (s : (P ∩ M).card ≤ 3)
    (loss : (front H R C ∩ P).card ≤ 1) :
    ((front H R (C ∪ P)) \ front H R C).card ≤ 1 := by
  by_contra! big
  have f : front H R C \ P ⊆ front H R (C ∪ P) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    obtain ⟨vr,nc,z,hz,e⟩ := mem_front.mp a
    exact mem_front.mpr ⟨vr,by simp [nc,b],z,mem_union_left _ hz,e⟩
  have le : (front H R C \ P).card ≤ (front H R (C ∪ P) ∩ front H R C).card :=
    card_le_card (subset_inter f sdiff_subset)
  have gt : (front H R C).card < (front H R (C ∪ P)).card := by
    have a := card_sdiff_add_card_inter (front H R C) P
    have b := card_sdiff_add_card_inter (front H R (C ∪ P)) (front H R C)
    omega
  have d : (C ∪ P) ∩ M ⊆ (C ∩ M) ∪ (P ∩ M) := by
    intro x hx
    simp only [mem_inter,mem_union] at hx ⊢
    tauto
  apply gt.not_ge
  refine pk.best _ (pk.base.trans subset_union_left) (union_subset pk.inc p) cp ?_
  have l := (card_le_card d).trans (card_union_le _ _)
  have m := pk.small
  omega



namespace Wide
variable (pk : Wide H R B C M)
include pk

lemma first_size : (front H R (stage H R C 1)).card ≤ (front H R C).card := by
  let D := front H R C
  let r (v : V) := (H v ∩ R) \ stage H R C 1
  have h : front H R (stage H R C 1) ⊆ D.biUnion r := by
    intro x hx
    obtain ⟨y,hy,e⟩ := predecessor (i := 0) hx
    obtain ⟨rx,nx,_⟩ := mem_front.mp hx
    exact mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨mem_inter.mpr ⟨e,rx⟩,nx⟩⟩
  have small (v) (l : v ∈ D) : (r v).card ≤ 1 := by
    obtain ⟨vr,_,j⟩ := mem_front.mp l
    have s : ({v} : Finset V) ⊆ R := by simpa using vr
    have p : conn H (C ∪ {v}) := grow H _ _ pk.con (by simpa using j)
    have w := pk.fresh s p ((card_le_card inter_subset_left).trans (by simp))
      ((card_le_card inter_subset_right).trans (by simp))
    refine (card_le_card ?_).trans w
    intro x e
    obtain ⟨t,n⟩ := mem_sdiff.mp e
    obtain ⟨xv,xr⟩ := mem_inter.mp t
    rw [stage,stage,mem_union,not_or] at n
    refine mem_sdiff.mpr ⟨locate xr ?_ ⟨v,mem_union_right _ (mem_singleton_self _),xv⟩,n.2⟩
    exact fun q => (mem_union.mp q).elim n.1 (fun f => n.2 (by rw [mem_singleton.mp f]; exact l))
  exact (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum small).trans_eq (by simp [D])))

lemma path (sym : Sym H) (nl : ∀ x, x ∉ H x)
    (deg : ∀ x ∈ M, 3 ≤ (H x ∩ R).card)
    (h : x ∈ front H R (stage H R C (i+1))) :
    (1 ≤ i → x ∉ M) ∧
    ∃ P, P ⊆ R ∧ conn H (C ∪ P) ∧ (P ∩ M).card ≤ 2 ∧
      (front H R C ∩ P).card = 1 ∧ x ∈ P ∧ P ⊆ insert x (stage H R C (i+1)) := by
  induction i generalizing x with
  | zero =>
    obtain ⟨P,pr,cp,sp,fp,xp,ps⟩ := route pk.con h
    exact ⟨by omega,P,pr,cp,(card_le_card inter_subset_left).trans sp,fp,xp,ps⟩
  | succ i ih =>
    obtain ⟨y,fy,e⟩ := predecessor h
    obtain ⟨_,P,pr,cp,sp,fp,yp,ps⟩ := ih fy
    have xr := (mem_front.mp h).1
    have nx := (mem_front.mp h).2.1
    have fx : x ∉ front H R C := by
      intro ex
      apply nx
      apply stages H R C (show 1 ≤ i+1+1 by omega)
      rw [stage,stage]
      exact mem_union_right _ ex
    have pi : P ⊆ stage H R C (i+1+1) :=
      ps.trans (insert_subset (by rw [stage]; exact mem_union_right _ fy) (later _ _ _ _))
    have eq : C ∪ insert x P = (C ∪ P) ∪ {x} := by ext; simp
    have jp : adj H (C ∪ P) x := ⟨y,mem_union_right _ yp,e⟩
    have c : conn H (C ∪ insert x P) := by rw [eq]; exact grow H _ _ cp (by simpa using jp)
    have eq' : (front H R C ∩ insert x P).card = 1 := by
      rwa [show front H R C ∩ insert x P = front H R C ∩ P by
        ext u; simp only [mem_inter,mem_insert]; grind]
    have le : (insert x P ∩ M).card ≤ 3 := by
      have s : insert x P ∩ M ⊆ insert x (P ∩ M) := by
        intro v hv
        simp only [mem_inter,mem_insert] at hv ⊢
        tauto
      exact (card_le_card s).trans ((card_insert_le _ _).trans (Nat.add_le_add_right sp _))
    have b := pk.fresh (insert_subset xr pr) c le eq'.le
    have sub : H x ∩ R ⊆ insert y (front H R (C ∪ insert x P) \ front H R C) := by
      intro z g
      obtain ⟨zx,zr⟩ := mem_inter.mp g
      have n : z ∉ stage H R C (i+1) := fun t => nx (touch_next t xr ((sym _ _).mp zx))
      by_cases m : z = y
      · exact mem_insert.mpr (.inl m)
      have zp : z ∉ P := fun t => (mem_insert.mp (ps t)).elim m n
      have q : z ∉ C ∪ insert x P := by
        rw [mem_union,mem_insert]
        exact fun u => u.elim (fun r => n (start _ _ _ _ r)) (fun a =>
          a.elim (fun e => nl _ (e ▸ zx)) zp)
      refine mem_insert_of_mem (mem_sdiff.mpr ⟨locate zr q
        ⟨x,mem_union_right _ (mem_insert_self _ _),zx⟩,?_⟩)
      intro t
      apply n
      apply stages H R C (show 1 ≤ i+1 by omega)
      rw [stage,stage]
      exact mem_union_right _ t
    have u := (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right b _))
    have no : x ∉ M := fun m => (by decide : ¬3 ≤ 1+1) ((deg _ m).trans u)
    refine ⟨fun _ => no,insert x P,insert_subset xr pr,c,?_,eq',mem_insert_self _ _,
      insert_subset_insert _ pi⟩
    rwa [show insert x P ∩ M = P ∩ M by ext; simp only [mem_inter,mem_insert]; grind]

lemma marks (sym : Sym H) (nl : ∀ x, x ∉ H x) (deg : ∀ x ∈ M, 3 ≤ (H x ∩ R).card)
    (i : ℕ) (hx : x ∈ stage H R C i) (m : x ∈ M) : x ∈ stage H R C 2 := by
  induction i with
  | zero => exact start _ _ _ _ hx
  | succ i ih =>
    by_cases t : i ≤ 1
    · exact stages H R C (show i+1 ≤ 2 by omega) hx
    rw [stage] at hx
    rcases mem_union.mp hx with h|h
    · exact ih h
    cases i with
    | zero => omega
    | succ i => exact ((pk.path sym nl deg h).1 (by omega) m).elim

end Wide


variable [Fintype V]
variable {A U X Y D : Finset V} {r : V → ℕ}

lemma wide_count (sym : Sym G) (th : Thin G k) (cb : conn G B)
    (nb : B.Nonempty) (ca : conn G A) (cu : conn G (R ∪ U))
    (br : B ⊆ R) (ar : Disjoint A R) (au : Disjoint A U) (ur : Disjoint U R)
    (hits : ∀ x ∈ R, x ∉ B → adj G A x)
    (mr : M ⊆ R \ B)
    (deg : ∀ x ∈ M, 3 ≤ (torso G R U x).card) : M.card ≤ 5*k := by
  classical
  let H := torso G R U
  have bm : Disjoint B M := disjoint_left.mpr fun _ h m => (mem_sdiff.mp (mr m)).2 h
  obtain ⟨C,z⟩ := wide (t_root cb br U) br bm
  have fk := front_count th ca z.inc ar au ur z.con
    (fun _ h n => hits _ h (fun w => n (z.base w)))
  let Q := R.filter fun v => ∃ n, v ∈ stage H R C n
  have rq : R ⊆ Q := by
    obtain ⟨b,hb⟩ := nb
    apply t_reach sym cu (show Q ⊆ R from filter_subset _ _)
      ⟨b,mem_filter.mpr ⟨br hb,0,z.base hb⟩⟩ _ ur
    rintro v rv ⟨y,yq,e⟩
    obtain ⟨n,w⟩ := (mem_filter.mp yq).2
    exact mem_filter.mpr ⟨rv,n+1,touch_next w rv e⟩
  have high (x) (m : x ∈ M) : 3 ≤ (H x ∩ R).card := by
    rw [inter_eq_left.mpr (t_sub _ _ _ _)]
    exact deg _ m
  have sub : M ⊆ (C ∩ M) ∪ front H R C ∪ front H R (stage H R C 1) := by
    intro x m
    obtain ⟨i,j⟩ := (mem_filter.mp (rq (mem_sdiff.mp (mr m)).1)).2
    have b := z.marks (t_sym sym _ _) (t_nl _ _ _) high i j m
    rw [stage] at b
    rcases mem_union.mp b with a|a
    · rw [stage,stage] at a
      exact mem_union_left _ ((mem_union.mp a).elim
        (fun c => mem_union_left _ (mem_inter.mpr ⟨c,m⟩)) (mem_union_right _))
    exact mem_union_right _ a
  have t := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have l := z.first_size
  have p := z.small
  unfold H at *
  omega

def preserves (G : V → Finset V) (X Y B : Finset V) (r : V → ℕ) :=
  ∀ x ∈ X, x ∉ B → adj G Y x ∨ adj G B x ∨ 5 ≤ (G x ∩ prior X r x).card

omit [Fintype V] in
lemma marks_degree (sym : Sym G) (nl : ∀ x, x ∉ G x) (br : B ⊆ R)
    (quiet : ∀ x ∈ X \ R, ¬adj G Y x)
    (o : preserves G X Y B r)
    (xr : x ∈ R) (xb : x ∉ B) (n : ¬adj (torso G R (X \ R)) B x)
    (f : adj G B x ∨ 3 ≤ (G x ∩ X).card) :
    3 ≤ (torso G R (X \ R) x).card := by
  have nb : ¬adj G B x := by
    rintro ⟨b,hb,e⟩
    exact n ⟨b,hb,t_edge (br hb) xr (by rintro rfl; contradiction) e⟩
  by_cases s : G x ∩ X ⊆ R
  · refine (f.resolve_left nb).trans (card_le_card ?_)
    intro y h
    exact t_edge xr (s h) (by rintro rfl; exact nl x (mem_inter.mp h).1) (mem_inter.mp h).1
  obtain ⟨y,j,k⟩ := not_subset.mp s
  obtain ⟨e,m⟩ := mem_inter.mp j
  have a := mem_sdiff.mpr ⟨m,k⟩
  obtain ⟨z,hz,c⟩ := exists_min_image _ r
    (show (cell G (X \ R) y).Nonempty from ⟨y,cell_mem _ a⟩)
  have q := cell_sub _ _ _ hz
  obtain ⟨zx,nz⟩ := mem_sdiff.mp q
  have u := (o z zx (fun b => nz (br b))).resolve_left (quiet _ q)
  have jx := hits_edge a ((sym _ _).mp e)
  rcases u with ⟨b,t,w⟩|u
  · exact (n ⟨b,t,t_clique (br t) xr (by rintro rfl; contradiction) a
      ⟨z,hz,(sym _ _).mp w⟩ jx⟩).elim
  have t : G z ∩ prior X r z ⊆ insert x (torso G R (X \ R) x) := by
    intro v hv
    obtain ⟨g,j⟩ := mem_inter.mp hv
    obtain ⟨vx,b⟩ := mem_filter.mp j
    have vr : v ∈ R := by
      by_contra nt
      have w := mem_sdiff.mpr ⟨vx,nt⟩
      have i := cell_mem G w
      rw [← cell_edge q w g,← cell_eq hz] at i
      exact b.not_ge (c _ i)
    by_cases ne : x = v
    · exact mem_insert.mpr (.inl ne.symm)
    exact mem_insert_of_mem (t_clique xr vr ne a jx ⟨z,hz,g⟩)
  have l := u.trans ((card_le_card t).trans (card_insert_le _ _))
  omega

theorem large_boundary (sym : Sym G) (nl : ∀ x, x ∉ G x) (th : Thin G k)
    (cb : conn G B) (nb : B.Nonempty) (cx : conn G X) (cy : conn G Y)
    (bx : B ⊆ X) (xy : Disjoint X Y) (o : preserves G X Y B r)
    (charge : ∀ x ∈ D, x ∈ X ∧ x ∉ B ∧ adj G Y x ∧ (adj G B x ∨ 3 ≤ (G x ∩ X).card)) :
    D.card ≤ 6*k := by
  classical
  let R := B ∪ X.filter (adj G Y)
  let U := X \ R
  let H := torso G R U
  have rx : R ⊆ X := union_subset bx (filter_subset _ _)
  have br : B ⊆ R := subset_union_left
  have cu : conn G (R ∪ U) := by
    rw [show R ∪ U = X by
      ext v
      simp only [U,mem_union,mem_sdiff]
      have h := fun t => rx (t : v ∈ R)
      tauto]
    exact cx
  have ar := xy.symm.mono_right rx
  have au : Disjoint Y U := xy.symm.mono_right sdiff_subset
  have ur : Disjoint U R := sdiff_disjoint
  have marked (v) (rv : v ∈ R) (z : v ∉ B) := (mem_filter.mp ((mem_union.mp rv).resolve_left z)).2
  have quiet (v) (h : v ∈ X \ R) : ¬adj G Y v := by
    obtain ⟨i,j⟩ := mem_sdiff.mp h
    exact fun g => j (mem_union_right _ (mem_filter.mpr ⟨i,g⟩))
  let F := front H R B
  have fk : F.card ≤ k := front_count th cy br ar au ur (t_root cb br U) marked
  have dr (v) (e : v ∈ D) : v ∈ R \ B := by
    obtain ⟨a,b,g,_⟩ := charge _ e
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨a,g⟩),b⟩
  have a : (D \ F).card ≤ 5*k := by
    refine wide_count sym th cb nb cy cu br ar au ur marked
      (fun _ h => dr _ (mem_sdiff.mp h).1) ?_
    intro v m
    obtain ⟨d,f⟩ := mem_sdiff.mp m
    obtain ⟨vr,vb⟩ := mem_sdiff.mp (dr _ d)
    exact marks_degree sym nl br quiet o vr vb (fun e => f (locate vr vb e))
      (charge v d).2.2.2
  have b := (card_le_card (inter_subset_right (s₁ := D))).trans fk
  have h := card_sdiff_add_card_inter D F
  omega

end Cover.Voltage.Slabs
end

