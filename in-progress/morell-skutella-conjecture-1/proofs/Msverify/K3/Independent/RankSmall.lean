import Msverify.K3.Independent.RankPack

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ} {P S : Events n} {L R X E K H : Finset (Fin n)}
  {x y z k : Fin n} {e : Fin n → Fin n → Prop}

theorem Pack.single (g : Pack D b P L R e) (hb : b ≤ D)
    (sub : E ⊆ L) (sm : E.card ≤ D) (one : Stable e E) :
    Pack D b (E::P) L R e := by
  have free (x y k) (h : Both D b P x y k)
      (f : k ∈ E → x ∉ E ∧ y ∉ E) (c : x ∈ E → y ∈ E → b ≤ E.card) :
      Both D b (E::P) x y k :=
    h.small sm hb f c (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨g.sub,g.size,g.ends,g.sym,g.tri,g.deg,?_,?_⟩
  · intro x y h z hz
    exact free x y z (g.edge h _ hz) (fun a => (hz (sub a)).elim)
      (fun a c => (one a c h).elim)
  intro X sx st cnt no W yes neg
  have safe (i j k) (hi : i ∈ X) (hj : j ∈ X) (a : e i k)
      (hk : k ∈ E) : i ∉ E ∧ j ∉ E :=
    ⟨fun h => one h hk a,fun h => one h hk (g.neighbor sx st hi hj a)⟩
  obtain ⟨x,hx,y,hy,wx,wy,k,a,p⟩ := g.more sx st cnt no W yes neg
  by_cases c : x ∈ E → y ∈ E → b ≤ E.card
  · exact ⟨x,hx,y,hy,wx,wy,k,a,free _ _ _ p (safe _ _ _ hx hy a) c⟩
  push Not at c
  have miss : ∃ j ∈ X, j ∉ E := by
    by_contra! h
    have := card_le_card (show X ⊆ E from fun _ hj => h _ hj)
    omega
  obtain ⟨i,hi,j,hj,ei,ej,t,it,r⟩ := g.more sx st cnt no (· ∈ E) ⟨x,hx,c.1⟩ miss
  have m (u) (eu : u ∈ E) : Both D b (E::P) u j t :=
    r.small sm hb (safe _ _ _ hi hj it) (fun _ h => (ej h).elim)
      (Or.inr ⟨ei,eu⟩) (Or.inl rfl) (Or.inl rfl)
  by_cases w : W j
  · exact ⟨j,hj,y,hy,w,wy,t,g.neighbor sx st hi hj it,(m y c.2.1).symm⟩
  exact ⟨x,hx,j,hj,wx,w,t,g.neighbor sx st hi hx it,m x c.1⟩

/-- Edges across a set that contains an edge itself. -/
theorem Pack.cross (g : Pack D b P L R e) (inn : ¬ Stable e E) (z) (hz : z ∈ R) :
    ∃ x ∈ E, e x z := by
  by_contra no
  apply inn
  intro x y hx hy a
  exact (g.tri a hz).elim (fun f => no ⟨x,hx,f⟩) (fun f => no ⟨y,hy,f⟩)

def Cross (E K : Finset (Fin n)) (x y : Fin n) : Prop :=
  (x ∈ E ∧ y ∈ K) ∨ (y ∈ E ∧ x ∈ K)

theorem split_stable {a : Fin n → Fin n → Prop} (incl : X ⊆ E ∪ K)
    (st : Stable a X) (all : ∀ x ∈ E, ∀ k ∈ K, a x k) : X ⊆ E ∨ X ⊆ K := by
  by_cases inE : ∃ x ∈ X, x ∈ E
  · obtain ⟨x,hx,u⟩ := inE
    exact Or.inl fun y hy => (mem_union.mp (incl hy)).resolve_right (fun v => st hx hy (all x u y v))
  exact Or.inr fun y hy => (mem_union.mp (incl hy)).resolve_left (fun v => inE ⟨y,hy,v⟩)

theorem event_connected {a : Fin n → Fin n → Prop} (P : Events n)
    (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (dis : Disjoint E K)
    (many : b < K.card) (big : D+b < E.card + K.card)
    (all : ∀ x ∈ E, ∀ k ∈ K, a x k) (sub : X ⊆ E) (cnt : b < X.card) :
    Connected D b (E::P) a X := by
  obtain ⟨k,hk,h⟩ := together P (by omega) hd.le hn dis (cnt.le.trans (card_le_card sub))
    (by omega) big.le
  rintro W ⟨x,hx,u⟩ ⟨y,hy,v⟩
  exact ⟨x,hx,y,hy,u,v,k,all _ (sub hx) _ hk,h _ (sub hx) _ (sub hy),h _ (sub hy) _ (sub hx)⟩

def Join (E K : Finset (Fin n)) (e : Fin n → Fin n → Prop) (x y : Fin n) :=
  Cross E K x y ∨ (x ∈ K ∧ y ∈ K ∧ e x y)

theorem Pack.reset (g : Pack D b P L R e) (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (sub : E ⊆ L) (sm : E.card ≤ D) (inn : ¬ Stable e E) : Packed D b (E::P) L := by
  let K := R \ E
  have ks (k) (h : k ∈ K) := mem_sdiff.mp h
  have dis : Disjoint E K := disjoint_left.mpr (fun _ a h => (ks _ h).2 a)
  have rs : R ⊆ E ∪ K := fun x hx => mem_union.mpr (or_iff_not_imp_left.mpr
    (fun u => mem_sdiff.mpr ⟨hx,u⟩))
  have big := g.size.trans_le (card_le_card rs)
  have sum := big
  rw [card_union_of_disjoint dis] at sum
  have many : b < K.card := by omega
  let a := Join E K e
  have cross (i) (h : i ∈ E) (k) (u : k ∈ K) : a i k := Or.inl (Or.inl ⟨h,u⟩)
  have symm {x y} (h : a x y) : a y x := by
    rcases h with q|⟨i,j,f⟩
    · exact Or.inl (Or.symm q)
    exact Or.inr ⟨j,i,g.sym f⟩
  have leave (x) (h : x ∈ K) (y) (hy : e x y) : a x y := by
    by_cases ye : y ∈ E
    · exact symm (cross _ ye _ h)
    exact Or.inr ⟨h,mem_sdiff.mpr ⟨(g.ends hy).2.1,ye⟩,hy⟩
  have edge (x) (h : x ∈ E) (y) (u : y ∈ K) (z) (w : z ∉ L) : Both D b (E::P) x y z := by
    obtain ⟨i,r,f⟩ := g.cross inn y (ks _ u).1
    exact (g.edge f _ w).small sm hd.le (fun p => (w (sub p)).elim)
      (fun _ p => ((ks _ u).2 p).elim) (Or.inr ⟨r,h⟩) (Or.inl rfl) (Or.inl rfl)
  refine ⟨E ∪ K,a,union_subset sub (sdiff_subset.trans g.sub),big,?_,@symm,?_,?_,?_,?_⟩
  · rintro x y ((⟨i,j⟩|⟨j,i⟩)|⟨i,j,f⟩)
    · exact ⟨mem_union_left _ i,mem_union_right _ j,fun h => (ks _ j).2 (h ▸ i)⟩
    · exact ⟨mem_union_right _ i,mem_union_left _ j,fun h => (ks _ i).2 (h.symm ▸ j)⟩
    exact ⟨mem_union_right _ i,mem_union_right _ j,(g.ends f).2.2⟩
  · intro x y z h hz
    rcases mem_union.mp hz with t|t
    · rcases h with (⟨_,j⟩|⟨_,i⟩)|⟨i,_,_⟩
      · exact Or.inr (symm (cross _ t _ j))
      · exact Or.inl (symm (cross _ t _ i))
      exact Or.inl (symm (cross _ t _ i))
    rcases h with (⟨i,_⟩|⟨j,_⟩)|⟨i,j,f⟩
    · exact Or.inl (cross _ i _ t)
    · exact Or.inr (cross _ j _ t)
    exact (g.tri f (ks _ t).1).imp (leave _ i _) (leave _ j _)
  · intro x hx
    rcases mem_union.mp hx with q|q
    · exact ⟨K,many,cross _ q⟩
    obtain ⟨U,m,us⟩ := g.deg _ (ks _ q).1
    exact ⟨U,m,fun y hy => leave _ q y (us _ hy)⟩
  · rintro x y ((⟨i,j⟩|⟨j,i⟩)|⟨i,j,f⟩) z w
    · exact edge _ i _ j _ w
    · exact (edge _ j _ i _ w).symm
    exact (g.edge f _ w).small sm hd.le (fun p => (w (sub p)).elim)
      (fun p => ((ks _ i).2 p).elim) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  intro X sx st cnt no
  rcases split_stable sx st cross with p|p
  · exact event_connected P hn hb hd dis many sum cross p cnt
  have old : Stable e X := fun _ _ i j f => st i j (leave _ (p i) _ f)
  have thin : ¬ ∃ U : Finset (Fin n), D ≤ U.card ∧ ∀ x ∈ X, ∀ k ∈ U, e x k := by
    rintro ⟨U,s,r⟩
    exact no ⟨U,s,fun x i k j => leave _ (p i) _ (r _ i _ j)⟩
  intro W yes neg
  obtain ⟨x,hx,y,hy,wx,wy,k,r,m⟩ := g.more (p.trans sdiff_subset) old cnt thin W yes neg
  have u := (ks _ (p hx)).2
  have v := (ks _ (p hy)).2
  exact ⟨x,hx,y,hy,wx,wy,k,leave _ (p hx) _ r,m.small sm hd.le
    (fun _ => ⟨u,v⟩) (fun h => (u h).elim) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)⟩

end Msverify.K3.LastEvent
