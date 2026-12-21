module
public import PlanarCover.Criterion
/-! Growing by up to three vertices at a time gives a sparse interface. -/
@[expose] public section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {H : V → Finset V} {R B C P Q : Finset V} {x y z : V}

noncomputable def front (H : V → Finset V) (R C : Finset V) : Finset V := by
  classical
  exact R.filter (fun x => x ∉ C ∧ adj H C x)

@[simp] lemma mem_front : x ∈ front H R C ↔ x ∈ R ∧ x ∉ C ∧ adj H C x := by
  classical
  simp [front]

noncomputable def stage (H : V → Finset V) (R C : Finset V) : ℕ → Finset V
  | 0 => C
  | i+1 => stage H R C i ∪ front H R (stage H R C i)

lemma later (H : V → Finset V) (R C : Finset V) (i : ℕ) :
    stage H R C i ⊆ stage H R C (i+1) := by rw [stage]; exact subset_union_left

lemma stages (H : V → Finset V) (R C : Finset V) {i j : ℕ} (le : i ≤ j) :
    stage H R C i ⊆ stage H R C j :=
  (monotone_nat_of_le_succ (f := stage H R C) (later H R C)) le

lemma start (H : V → Finset V) (R C : Finset V) (i : ℕ) :
    C ⊆ stage H R C i := by simpa only [stage] using stages H R C (Nat.zero_le i)

lemma stage_sub (H : V → Finset V) (sub : C ⊆ R) (i : ℕ) : stage H R C i ⊆ R := by
  induction i with
  | zero => exact sub
  | succ i ih =>
    rw [stage]
    exact union_subset ih (fun _ e => (mem_front.mp e).1)

lemma stage_conn (cc : conn H C) (R : Finset V) (i : ℕ) : conn H (stage H R C i) := by
  induction i with
  | zero => exact cc
  | succ i ih =>
    rw [stage]
    exact grow _ _ _ ih (fun _ e => (mem_front.mp e).2.2)

lemma touch_next (nx : x ∈ stage H R C i) (yr : y ∈ R) (e : y ∈ H x) :
    y ∈ stage H R C (i+1) := by
  rw [stage]
  by_cases hy : y ∈ stage H R C i
  · exact mem_union_left _ hy
  exact mem_union_right _ (mem_front.mpr ⟨yr,hy,x,nx,e⟩)

structure Peak (H : V → Finset V) (R B C : Finset V) : Prop where
  base : B ⊆ C
  inc : C ⊆ R
  con : conn H C
  small : (C \ B).card ≤ 3*(front H R C).card
  best : ∀ D, B ⊆ D → D ⊆ R → conn H D → (D \ B).card ≤ 3*(front H R D).card →
      (front H R D).card ≤ (front H R C).card

lemma peak [Fintype V] (cb : conn H B) (br : B ⊆ R) : ∃ C, Peak H R B C := by
  classical
  let W := univ.filter fun D => B ⊆ D ∧ D ⊆ R ∧ conn H D ∧
    (D \ B).card ≤ 3*(front H R D).card
  have b : B ∈ W := mem_filter.mpr ⟨mem_univ _,Subset.rfl,br,cb,by simp⟩
  obtain ⟨D,hd,m⟩ := exists_max_image W (fun D => (front H R D).card) ⟨B,b⟩
  obtain ⟨_,i,j,c,l⟩ := mem_filter.mp hd
  exact ⟨D,i,j,c,l,fun S a d p s => m S (mem_filter.mpr ⟨mem_univ _,a,d,p,s⟩)⟩

lemma Peak.fresh (pk : Peak H R B C)
    (p : P ⊆ R) (cp : conn H (C ∪ P)) (s : P.card ≤ 3)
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
  have d : (C ∪ P) \ B ⊆ (C \ B) ∪ P := by
    intro x hx
    simp only [mem_sdiff,mem_union] at *
    tauto
  apply gt.not_ge
  refine pk.best _ (pk.base.trans subset_union_left) (union_subset pk.inc p) cp ?_
  have l := (card_le_card d).trans (card_union_le _ _)
  have m := pk.small
  omega


lemma locate (rx : x ∈ R) (nx : x ∉ C) (e : adj H C x) : x ∈ front H R C :=
  mem_front.mpr ⟨rx,nx,e⟩

lemma predecessor {i : ℕ} (h : x ∈ front H R (stage H R C (i+1))) :
    ∃ y ∈ front H R (stage H R C i), x ∈ H y := by
  obtain ⟨rx,nx,y,hy,e⟩ := mem_front.mp h
  rw [stage] at hy
  exact ⟨y,(mem_union.mp hy).resolve_left (fun w => nx (touch_next w rx e)),e⟩

lemma route (cc : conn H C) {i : ℕ} (h : x ∈ front H R (stage H R C i)) :
    ∃ P, P ⊆ R ∧ conn H (C ∪ P) ∧ P.card ≤ i+1 ∧ (front H R C ∩ P).card = 1 ∧
      x ∈ P ∧ P ⊆ insert x (stage H R C i) := by
  induction i generalizing x with
  | zero =>
    rw [stage] at h
    obtain ⟨rx,nx,g⟩ := mem_front.mp h
    exact ⟨{x},by simpa using rx,grow H C _ cc (by simpa using g),
      by simp,by simp [h],mem_singleton_self _,by simp⟩
  | succ i ih =>
    obtain ⟨y,fy,ey⟩ := predecessor h
    obtain ⟨P,pr,cp,sp,fp,yp,ps⟩ := ih fy
    have rx := (mem_front.mp h).1
    have nx := (mem_front.mp h).2.1
    have fx : x ∉ front H R C := by
      intro ex
      apply nx
      apply stages H R C (show 1 ≤ i+1 by omega)
      rw [stage,stage]
      exact mem_union_right _ ex
    have pi : P ⊆ stage H R C (i+1) :=
      ps.trans (insert_subset (by rw [stage]; exact mem_union_right _ fy) (later H R C i))
    have eq : C ∪ insert x P = (C ∪ P) ∪ {x} := by ext; simp
    have jp : adj H (C ∪ P) x := ⟨y,mem_union_right _ yp,ey⟩
    refine ⟨insert x P,insert_subset rx pr,by rw [eq]; exact grow H _ _ cp (by simpa using jp),
      (card_insert_le _ _).trans (Nat.add_le_add_right sp _),?_,mem_insert_self _ _,
      insert_subset_insert _ pi⟩
    have eq' : front H R C ∩ insert x P = front H R C ∩ P := by
      ext u
      simp only [mem_inter,mem_insert]
      grind
    rwa [eq']

lemma Peak.sparse (pk : Peak H R B C) {i : ℕ} (ih : i ≤ 2)
    (h : x ∈ front H R (stage H R C i)) :
    ((H x ∩ R) \ stage H R C (i+1)).card ≤ 1 := by
  obtain ⟨P,pr,cp,sp,fp,xp,ps⟩ := route pk.con h
  refine (card_le_card ?_).trans (pk.fresh pr cp (by omega) fp.le)
  intro v hv
  obtain ⟨q,n⟩ := mem_sdiff.mp hv
  obtain ⟨vx,vr⟩ := mem_inter.mp q
  have sub : C ∪ P ⊆ stage H R C (i+1) :=
    union_subset (start ..) (ps.trans (insert_subset
      (by rw [stage]; exact mem_union_right _ h) (later ..)))
  refine mem_sdiff.mpr ⟨locate vr (fun hn => n (sub hn)) ⟨x,mem_union_right _ xp,vx⟩,?_⟩
  intro m
  apply n
  apply stages H R C (show 1 ≤ i+1 by omega)
  rw [stage,stage]
  exact mem_union_right _ m

lemma Peak.bound_next (pk : Peak H R B C) {i : ℕ} (ih : i ≤ 2) :
    (front H R (stage H R C (i+1))).card ≤ (front H R (stage H R C i)).card := by
  let L := front H R (stage H R C i)
  let D := fun x => ((H x ∩ R) \ stage H R C (i+1))
  have sub : front H R (stage H R C (i+1)) ⊆ L.biUnion D := by
    intro x hx
    obtain ⟨y,hy,e⟩ := predecessor hx
    obtain ⟨rx,nx,_⟩ := mem_front.mp hx
    exact mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨mem_inter.mpr ⟨e,rx⟩,nx⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le).trans
    ((sum_le_sum (s := L) (fun x hx => pk.sparse ih hx)).trans_eq (by simp [L])))

lemma Peak.bound (pk : Peak H R B C) {i : ℕ} (ih : i ≤ 3) :
    (front H R (stage H R C i)).card ≤ (front H R C).card := by
  induction i with
  | zero => simp [stage]
  | succ i k => exact (pk.bound_next (i := i) (by omega)).trans (k (by omega))

lemma Peak.marked (pk : Peak H R B C) {i : ℕ} (ih : i ≤ 4) :
    (stage H R C i \ B).card ≤ (3+i)*(front H R C).card := by
  induction i with
  | zero => simpa only [stage,Nat.add_zero] using pk.small
  | succ i k =>
    rw [stage]
    have j : (stage H R C i ∪ front H R (stage H R C i)) \ B ⊆
        (stage H R C i \ B) ∪ front H R (stage H R C i) := by
      intro v hv
      simp only [mem_union,mem_sdiff] at *
      tauto
    refine (card_le_card j).trans ((card_union_le _ _).trans ?_)
    rw [← Nat.add_assoc,add_mul,one_mul]
    exact Nat.add_le_add (k (by omega)) (pk.bound (by omega))


lemma Peak.fan (pk : Peak H R B C) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 2)
    (h : x ∈ front H R (stage H R C i)) (nl : x ∉ H x) (yr : y ∈ R) (zr : z ∈ R)
    (e : y ∈ H x) (f : z ∈ H x)
    (j : y ∉ stage H R C i) (l : z ∉ stage H R C i) : y = z := by
  obtain ⟨P,pr,cp,sp,fp,xp,ps⟩ := route pk.con h
  have aux (w) (r : w ∈ R) (a : w ∈ H x) (n : w ∉ stage H R C i) :
      w ∈ front H R (C ∪ P) \ front H R C := by
    have nc : w ∉ C := fun t => n (start H R C i t)
    have np : w ∉ P := fun t =>
      (mem_insert.mp (ps t)).elim (fun e => nl (e ▸ a)) n
    refine mem_sdiff.mpr ⟨locate r (by simp [nc,np]) ⟨x,mem_union_right _ xp,a⟩,fun u => n ?_⟩
    apply stages H R C lo
    rw [stage,stage]
    exact mem_union_right _ u
  exact card_le_one.mp (pk.fresh pr cp (by omega) fp.le) y (aux y yr e j) z (aux z zr f l)

lemma Peak.no_triangle (pk : Peak H R B C) (sym : Sym H) (nl : ∀ x, x ∉ H x)
    {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 2)
    (xq : x ∈ stage H R C (i+1)) (yr : y ∈ R) (yn : y ∉ stage H R C (i+1))
    (xy : y ∈ H x) (zr : z ∈ R) (xz : z ∈ H x) (yz : z ∈ H y) : False := by
  have n : x ∉ stage H R C i := fun t => yn (touch_next t yr xy)
  have f := (mem_union.mp (show x ∈ stage H R C i ∪ front H R (stage H R C i)
    from by rw [← stage]; exact xq)).resolve_left n
  have j := fun h => yn (later H R C i h)
  have l := fun h => yn (touch_next h yr ((sym _ _).mp yz))
  have e := pk.fan lo hi f (nl x) yr zr xy xz j l
  exact nl y (e.symm ▸ yz)

lemma Peak.degree (pk : Peak H R B C) (sym : Sym H) (nl : ∀ x, x ∉ H x)
    (h : x ∈ front H R (stage H R C 2)) :
    ((H x) ∩ R).card ≤ 2 ∧ ¬adj H B x := by
  obtain ⟨P,pr,cp,sp,fp,xp,_⟩ := route pk.con h
  obtain ⟨rx,nx,_⟩ := mem_front.mp h
  have outside (y) (h : y ∈ H x) : y ∉ stage H R C 1 :=
    fun u => nx (touch_next u rx ((sym _ _).mp h))
  constructor
  · have c : (H x ∩ R) ⊆ ((P \ front H R C).erase x) ∪
        (front H R (C ∪ P) \ front H R C) := by
      intro y e
      obtain ⟨a,b⟩ := mem_inter.mp e
      have n := outside y a
      rw [stage,stage,mem_union,not_or] at n
      by_cases t : y ∈ P
      · exact mem_union_left _ (mem_erase.mpr ⟨by rintro rfl; exact nl y a,
          mem_sdiff.mpr ⟨t,n.2⟩⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨locate b (by simp [n.1,t])
        ⟨x,mem_union_right _ xp,a⟩,n.2⟩)
    have q : x ∈ P \ front H R C := by
      refine mem_sdiff.mpr ⟨xp,fun u => nx ?_⟩
      apply later H R C 1
      rw [stage,stage]
      exact mem_union_right _ u
    refine (card_le_card c).trans ((card_union_le _ _).trans ?_)
    rw [card_erase_of_mem q]
    have a := pk.fresh pr cp sp fp.le
    have b := card_sdiff_add_card_inter P (front H R C)
    rw [inter_comm] at fp
    omega
  · rintro ⟨y,hy,ey⟩
    exact outside y ((sym _ _).mp ey) (start H R C _ (pk.base hy))

end Cover.Voltage.Slabs

