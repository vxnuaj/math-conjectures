module
public import PlanarCover.Tolls
/-! Finite growth by neighbours of the root and a cardinality threshold. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G H : V → Finset V}
variable {A B U D X Y P Q : Finset V} {k p : ℕ} {x y : V}

def enough (G : V → Finset V) (p : ℕ) (B S : Finset V) (x : V) :=
  adj G B x ∨ p ≤ (G x ∩ S).card

def run (G : V → Finset V) (p : ℕ) (B U : Finset V) : ℕ → Finset V
  | 0 => B
  | n+1 => by
    classical
    exact run G p B U n ∪ U.filter (enough G p B (run G p B U n))

omit [Fintype V] in
lemma next_step (n : ℕ) :
    x ∈ run G p B U (n+1) ↔ x ∈ run G p B U n ∨
      x ∈ U ∧ enough G p B (run G p B U n) x := by
  classical
  simp [run]

def spread (G : V → Finset V) (p : ℕ) (B U : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ n, x ∈ run G p B U n)

lemma in_spread : x ∈ spread G p B U ↔ ∃ n, x ∈ run G p B U n := by
  classical
  simp [spread]

lemma seed (G : V → Finset V) (p : ℕ) (B U : Finset V) : B ⊆ spread G p B U :=
  fun _ h => in_spread.mpr ⟨0,h⟩

lemma run_sub (G : V → Finset V) (p : ℕ) (B U : Finset V) (n : ℕ) :
    run G p B U n ⊆ spread G p B U := fun _ h => in_spread.mpr ⟨n,h⟩

omit [Fintype V] in
lemma monotone_run (G : V → Finset V) (p : ℕ) (B U : Finset V) :
    Monotone (run G p B U) :=
  monotone_nat_of_le_succ fun n _ h => (next_step n).mpr (.inl h)

def moment (G : V → Finset V) (p : ℕ) (B U : Finset V) (x : V) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ run G p B U n then Nat.find h else 0

lemma enters (h : x ∈ spread G p B U) : x ∈ run G p B U (moment G p B U x) := by
  classical
  rw [moment,dif_pos (in_spread.mp h)]
  exact Nat.find_spec (in_spread.mp h)

omit [Fintype V] in
lemma time_le (h : x ∈ run G p B U n) : moment G p B U x ≤ n := by
  classical
  rw [moment,dif_pos (show ∃ i, x ∈ run G p B U i from ⟨n,h⟩)]
  exact Nat.find_min' _ h

def prior (S : Finset V) (r : V → ℕ) (x : V) := S.filter fun y => r y < r x

structure Growth (G : V → Finset V) (p : ℕ) (B S : Finset V) (r : V → ℕ) : Prop where
  inc : B ⊆ S
  added : ∀ x ∈ S, x ∉ B → enough G p B (prior S r x) x

lemma spread_step (h : x ∈ spread G p B U) (n : x ∉ B) :
    x ∈ U ∧ enough G p B (prior (spread G p B U) (moment G p B U) x) x := by
  have e := enters h
  generalize hm : moment G p B U x = t at e
  cases t with
  | zero => exact (n e).elim
  | succ t =>
    have nt : x ∉ run G p B U t := fun w => by have := time_le w; omega
    obtain ⟨xu,g⟩ := ((next_step t).mp e).resolve_left nt
    refine ⟨xu,g.imp_right fun k => k.trans (card_le_card (inter_subset_inter (Subset.refl _) ?_))⟩
    exact fun y hy => mem_filter.mpr ⟨run_sub _ _ _ _ _ hy, by rw [hm]; exact Nat.lt_succ_of_le (time_le hy)⟩

lemma grows (G : V → Finset V) (p : ℕ) (B U : Finset V) :
    Growth G p B (spread G p B U) (moment G p B U) :=
  ⟨seed ..,fun _ h n => (spread_step h n).2⟩

lemma spread_sub (G : V → Finset V) (p : ℕ) (h : B ⊆ U) : spread G p B U ⊆ U := by
  intro x e
  by_cases t : x ∈ B
  · exact h t
  exact (spread_step e t).1

lemma stopped (ux : x ∈ U) (n : x ∉ spread G p B U) :
    ¬adj G B x ∧ (G x ∩ spread G p B U).card < p := by
  let t := ∑ y ∈ spread G p B U, moment G p B U y
  have s : spread G p B U ⊆ run G p B U t := by
    intro y h
    exact monotone_run G p B U (single_le_sum (f := moment G p B U)
      (fun _ _ => Nat.zero_le _) h) (enters h)
  refine ⟨fun a => n (in_spread.mpr ⟨1,(next_step _).mpr (.inr ⟨ux,.inl a⟩)⟩),
    lt_of_not_ge (fun bad => n ?_)⟩
  exact in_spread.mpr ⟨t+1,(next_step _).mpr (.inr ⟨ux,.inr
    (bad.trans (card_le_card (inter_subset_inter (Subset.refl _) s)))⟩)⟩

def Subgraph (G H : V → Finset V) := ∀ x, G x ⊆ H x

lemma grow_mono (sub : Subgraph G H) (b : A ⊆ B) (l : U ⊆ D) :
    spread G p A U ⊆ spread H p B D := by
  intro x hx
  obtain ⟨n,h⟩ := in_spread.mp hx
  refine in_spread.mpr ⟨n,?_⟩
  clear hx
  induction n generalizing x with
  | zero => exact b h
  | succ n ih =>
    rw [next_step] at h ⊢
    rcases h with e|⟨m,e|e⟩
    · exact .inl (ih e)
    · obtain ⟨y,hy,g⟩ := e
      exact .inr ⟨l m,.inl ⟨_,b hy,sub _ g⟩⟩
    · exact .inr ⟨l m,.inr (e.trans (card_le_card (inter_subset_inter (sub x)
        (fun _ h => ih h))))⟩

variable {r : V → ℕ}
omit [Fintype V] in
lemma Growth.connected (h : Growth G p B X r) (sym : Sym G) (pos : 0 < p)
    (c : conn G B) : conn G X := by
  intro t e x y hx hy
  have lift (n : ℕ) (a : V) (ha : a ∈ X) (lt : r a ≤ n) : ∃ v ∈ B, t v = t a := by
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases u : a ∈ B
      · exact ⟨a,u,rfl⟩
      rcases h.added _ ha u with g|g
      · obtain ⟨b,hb,m⟩ := g
        exact ⟨b,hb,e b a (h.inc hb) ha m⟩
      obtain ⟨v,hv⟩ := card_pos.mp (pos.trans_le g)
      obtain ⟨z,pr⟩ := mem_inter.mp hv
      obtain ⟨av,rv⟩ := mem_filter.mp pr
      obtain ⟨b,hb,eq⟩ := ih _ (rv.trans_le lt) _ av le_rfl
      exact ⟨b,hb,eq.trans (e v a av ha ((sym _ _).mp z))⟩
  obtain ⟨a,b,ax⟩ := lift _ _ hx le_rfl
  obtain ⟨z,g,zy⟩ := lift _ _ hy le_rfl
  rw [← ax,← zy]
  exact c t (fun _ _ i j => e _ _ (h.inc i) (h.inc j)) _ _ b g


omit [Fintype V] in
lemma Growth.first (h : Growth G p B X r) (yq : y ∈ X \ Q) :
    ∃ z ∈ cell G (X \ Q) y, r z ≤ r y ∧
      (z ∈ B ∨ adj G B z ∨ ∃ T ⊆ Q, p ≤ T.card ∧ ∀ a ∈ T, a ∈ G z ∧ r a < r z) := by
  obtain ⟨z,m,s⟩ := exists_min_image _ r (show (cell G (X \ Q) y).Nonempty from
    ⟨y,cell_mem G yq⟩)
  refine ⟨z,m,s _ (cell_mem _ yq),?_⟩
  by_cases e : z ∈ B
  · exact .inl e
  have nz := cell_sub _ _ _ m
  rcases h.added _ (mem_sdiff.mp nz).1 e with j|j
  · exact .inr (.inl j)
  refine .inr (.inr ⟨_,?_,j,?_⟩)
  · intro a ha
    obtain ⟨g,l⟩ := mem_inter.mp ha
    obtain ⟨xa,f⟩ := mem_filter.mp l
    by_contra q
    have n := mem_sdiff.mpr ⟨xa,q⟩
    have u := cell_mem G n
    rw [← cell_edge nz n g,← cell_eq m] at u
    exact f.not_ge (s a u)
  · intro a ha
    obtain ⟨g,l⟩ := mem_inter.mp ha
    exact ⟨g,(mem_filter.mp l).2⟩

omit [Fintype V] in
lemma Growth.degree (h : Growth G p B X r) (sym : Sym G)
    (br : B ⊆ P) (px : P ⊆ X) (xp : x ∈ P) (xb : x ∉ B)
    (n : ¬adj (torso G P (X \ P)) B x) :
    p ≤ (torso G P (X \ P) x).card := by
  have nc : ¬adj G B x := by
    rintro ⟨b,hb,g⟩
    exact n ⟨b,hb,t_edge (br hb) xp (by rintro rfl; contradiction) g⟩
  have j := (h.added x (px xp) xb).resolve_left nc
  by_cases hit : ∃ y ∈ G x ∩ prior X r x, y ∉ P
  · obtain ⟨y,a,yp⟩ := hit
    obtain ⟨e,l⟩ := mem_inter.mp a
    obtain ⟨xy,lt⟩ := mem_filter.mp l
    have uy := mem_sdiff.mpr ⟨xy,yp⟩
    have g := hits_edge uy ((sym _ _).mp e)
    obtain ⟨z,m,b,w|⟨u,d,t⟩|⟨S,i,p',f⟩⟩ := h.first uy
    · exact ((mem_sdiff.mp (cell_sub _ _ _ m)).2 (br w)).elim
    · exact (n ⟨u,d,t_clique (br d) xp (by rintro rfl; contradiction)
        uy ⟨z,m,(sym _ _).mp t⟩ g⟩).elim
    · refine p'.trans (card_le_card ?_)
      intro a ha
      obtain ⟨ga,la⟩ := f _ ha
      exact t_clique xp (i ha) (by rintro rfl; omega) uy g ⟨z,m,ga⟩
  · refine j.trans (card_le_card ?_)
    intro a ha
    have i : a ∈ P := by by_contra m; exact hit ⟨a,ha,m⟩
    obtain ⟨g,l⟩ := mem_inter.mp ha
    have u := (mem_filter.mp l).2
    exact t_edge xp i (by rintro rfl; omega) g

lemma Growth.frontier (h : Growth G p B X r) (sym : Sym G) (th : Thin G k)
    (pos : 3 ≤ p) (cb : conn G B) (nb : B.Nonempty) (ca : conn G A) (d : Disjoint A X)
    (m : P ⊆ X \ B) (a : ∀ x ∈ P, adj G A x) : P.card ≤ 5*k := by
  let R := B ∪ P
  let U := X \ R
  let H := torso G R U
  have rx : R ⊆ X := union_subset h.inc (m.trans sdiff_subset)
  have br : B ⊆ R := subset_union_left
  obtain ⟨C,z⟩ := peak (t_root cb br U) br
  have ur : Disjoint U R := sdiff_disjoint
  have fk := front_count th ca z.inc (d.mono_right rx) (d.mono_right sdiff_subset)
    ur z.con (fun x g n => a x ((mem_union.mp g).resolve_left (fun w => n (z.base w))))
  have cov : R ⊆ stage H R C 2 := by
    have nc : conn G (R ∪ U) := by
      have eq : R ∪ U = X := by
        ext x
        simp only [U,mem_union,mem_sdiff]
        have j := fun t => rx (t : x ∈ R)
        tauto
      rw [eq]; exact h.connected sym (by omega) cb
    obtain ⟨b,hb⟩ := nb
    refine t_reach sym nc (stage_sub H z.inc _) ⟨b,start H R C 2 (z.base hb)⟩ ?_ ur
    intro x xr l
    by_contra q
    have b := z.degree (t_sym sym _ _) (t_nl _ _ _) (locate xr q l)
    have u := h.degree sym br rx xr (fun g => q (start _ _ _ _ (z.base g))) b.2
    have small := b.1
    rw [inter_eq_left.mpr (t_sub _ _ _ _)] at small
    exact (by decide : ¬3 ≤ 2) (pos.trans (u.trans small))
  have l : P ⊆ stage H R C 2 \ B := fun x hx =>
    mem_sdiff.mpr ⟨cov (mem_union_right _ hx),(mem_sdiff.mp (m hx)).2⟩
  exact ((card_le_card l).trans (z.marked (by decide))).trans (Nat.mul_le_mul_left 5 fk)

end Cover.Voltage.Slabs
end

