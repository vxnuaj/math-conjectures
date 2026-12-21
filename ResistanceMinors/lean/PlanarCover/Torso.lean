module
public import PlanarCover.Boundary
/-! Connectivity, compressed unmarked components and their contacts. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {R U D A B P Q X Y : Finset V} {x y z : V}

lemma overlap (ca : conn G A) (cb : conn G B) (xa : x ∈ A) (xb : x ∈ B) :
    conn G (A ∪ B) := by
  intro c e a b ha hb
  have eq (v) (hv : v ∈ A ∪ B) : c v = c x := by
    rcases mem_union.mp hv with m|m
    · exact ca c (fun i j h k => e i j (mem_union_left _ h) (mem_union_left _ k)) _ _ m xa
    · exact cb c (fun i j h k => e i j (mem_union_right _ h) (mem_union_right _ k)) _ _ m xb
  exact (eq a ha).trans (eq b hb).symm

def cell (G : V → Finset V) (U : Finset V) (x : V) : Finset V := by
  classical
  exact U.filter (fun y => ∃ S ⊆ U, conn G S ∧ x ∈ S ∧ y ∈ S)

@[simp] lemma mem_cell : y ∈ cell G U x ↔ ∃ S ⊆ U, conn G S ∧ x ∈ S ∧ y ∈ S := by
  classical
  unfold cell
  rw [mem_filter]
  exact and_iff_right_of_imp (by rintro ⟨S,i,_,_,t⟩; exact i t)

lemma cell_sub (G : V → Finset V) (U : Finset V) (x : V) : cell G U x ⊆ U := by
  classical
  exact filter_subset _ _

lemma cell_mem (G : V → Finset V) (ux : x ∈ U) : x ∈ cell G U x :=
  mem_cell.mpr ⟨{x},by simpa using ux,one G x,mem_singleton_self _,mem_singleton_self _⟩

lemma subset_cell (s : A ⊆ U) (c : conn G A) (h : x ∈ A) : A ⊆ cell G U x :=
  fun _ hx => mem_cell.mpr ⟨A,s,c,h,hx⟩

lemma cell_conn (G : V → Finset V) (U : Finset V) (x : V) : conn G (cell G U x) := by
  intro c e a b ha hb
  have eq (v) (hv : v ∈ cell G U x) : c v = c x := by
    obtain ⟨S,i,p,h,k⟩ := mem_cell.mp hv
    have m := subset_cell i p h
    exact p c (fun u w l r => e u w (m l) (m r)) _ _ k h
  exact (eq a ha).trans (eq b hb).symm

lemma cell_eq (h : y ∈ cell G U x) : cell G U x = cell G U y := by
  have a := subset_cell (cell_sub ..) (cell_conn _ _ _) h
  obtain ⟨S,i,p,k,l⟩ := mem_cell.mp h
  exact Subset.antisymm a (subset_cell (cell_sub ..) (cell_conn _ _ _) (subset_cell i p l k))

lemma cell_edge (ux : x ∈ U) (uy : y ∈ U) (e : y ∈ G x) : cell G U x = cell G U y := by
  have c := grow G {x} {y} (one G x) (by simpa [adj] using e)
  apply cell_eq
  apply subset_cell (union_subset (by simpa using ux) (by simpa using uy)) c <;> simp

def hits (G : V → Finset V) (U : Finset V) (z x : V) := adj G (cell G U z) x

lemma hits_edge (uz : z ∈ U) (e : x ∈ G z) : hits G U z x :=
  ⟨z,cell_mem G uz,e⟩

lemma hits_same (h : y ∈ cell G U z) (x : V) :
    hits G U z x ↔ hits G U y x := by unfold hits; rw [cell_eq h]

def torso (G : V → Finset V) (R U : Finset V) (x : V) : Finset V := by
  classical
  exact R.filter fun y => x ∈ R ∧ x ≠ y ∧
    (y ∈ G x ∨ ∃ z ∈ U, hits G U z x ∧ hits G U z y)

lemma arc : y ∈ torso G R U x ↔ x ∈ R ∧ y ∈ R ∧ x ≠ y ∧
    (y ∈ G x ∨ ∃ z ∈ U, hits G U z x ∧ hits G U z y) := by
  classical
  simp only [torso,mem_filter]
  tauto

lemma t_sym (sym : Sym G) (R U : Finset V) : Sym (torso G R U) := by
  intro x y
  simp only [arc]
  rw [sym]
  grind

lemma t_nl (G : V → Finset V) (R U : Finset V) (x : V) : x ∉ torso G R U x :=
  fun e => (arc.mp e).2.2.1 rfl

lemma t_sub (G : V → Finset V) (R U : Finset V) (x : V) : torso G R U x ⊆ R :=
  fun _ h => (arc.mp h).2.1

lemma t_edge (xr : x ∈ R) (yr : y ∈ R) (ne : x ≠ y) (e : y ∈ G x) :
    y ∈ torso G R U x := arc.mpr ⟨xr,yr,ne,.inl e⟩

lemma t_clique (xr : x ∈ R) (yr : y ∈ R) (ne : x ≠ y) (uz : z ∈ U)
    (hx : hits G U z x) (hy : hits G U z y) :
    y ∈ torso G R U x := arc.mpr ⟨xr,yr,ne,.inr ⟨z,uz,hx,hy⟩⟩

lemma t_root (cb : conn G B) (br : B ⊆ R) (U : Finset V) : conn (torso G R U) B := by
  intro c e
  apply cb
  intro a b ha hb g
  by_cases ne : a = b
  · rw [ne]
  exact e _ _ ha hb (t_edge (br ha) (br hb) ne g)


def sees (G : V → Finset V) (U : Finset V) (z : V) (P : Finset V) :=
  ∃ x ∈ P, hits G U z x

def liftSide (G : V → Finset V) (U P Q : Finset V) : Finset V := by
  classical
  exact P ∪ U.filter (fun z => sees G U z P ∧ ¬sees G U z Q)

lemma mem_lift : z ∈ liftSide G U P Q ↔ z ∈ P ∨ z ∈ U ∧ sees G U z P ∧ ¬sees G U z Q := by
  classical
  simp [liftSide]

lemma into (G : V → Finset V) (U P Q : Finset V) : P ⊆ liftSide G U P Q :=
  fun _ h => mem_lift.mpr (.inl h)

lemma through (G : V → Finset V) (U P Q : Finset V) : liftSide G U P Q ⊆ P ∪ U := by
  intro z e
  rcases mem_lift.mp e with h|h
  · exact mem_union_left _ h
  · exact mem_union_right _ h.1

lemma lifted (h : sees G U z P) (n : ¬sees G U z Q) :
    cell G U z ⊆ liftSide G U P Q := by
  intro y hy
  exact mem_lift.mpr (.inr ⟨cell_sub _ _ _ hy,by simpa only [sees,← hits_same hy] using h,
    by simpa only [sees,← hits_same hy] using n⟩)

lemma same_hue (c : V → Bool) (e : ∀ a b, a ∈ X → b ∈ X → b ∈ G a → c a = c b)
    (xz : x ∈ X) (sub : cell G U z ⊆ X) (hx : hits G U z x) (uz : z ∈ U) :
    c z = c x := by
  obtain ⟨a,ha,g⟩ := hx
  exact (cell_conn G U z c (fun u v i j => e u v (sub i) (sub j))
    z a (cell_mem G uz) ha).trans (e a x (sub ha) xz g)

lemma lift_by (h : ∀ c : V → Bool, (∀ a b, a ∈ liftSide G U P Q → b ∈ liftSide G U P Q →
      b ∈ G a → c a = c b) → ∀ a b, a ∈ P → b ∈ P → c a = c b) :
    conn G (liftSide G U P Q) := by
  intro c e a b ha hb
  have pick (v) (hv : v ∈ liftSide G U P Q) : ∃ x ∈ P, c v = c x := by
    rcases mem_lift.mp hv with t|⟨u,j,n⟩
    · exact ⟨v,t,rfl⟩
    have inc := lifted j n
    obtain ⟨x,hx,ex⟩ := j
    exact ⟨x,hx,same_hue c e (into _ _ _ _ hx) inc ex u⟩
  obtain ⟨x,hx,ax⟩ := pick _ ha
  obtain ⟨y,hy,by'⟩ := pick _ hb
  rw [ax,by',h c e _ _ hx hy]

lemma lift_direct (h : conn G P) (U Q : Finset V) : conn G (liftSide G U P Q) :=
  lift_by fun c e => h c (fun a b i j => e a b (into _ _ _ _ i) (into _ _ _ _ j))

lemma lift_conn (cp : conn (torso G R U) P)
    (good : ∀ z ∈ U, ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      hits G U z x → hits G U z y → ¬sees G U z Q) : conn G (liftSide G U P Q) := by
  apply lift_by
  intro c e
  apply cp
  intro x y hx hy l
  obtain ⟨_,_,ne,d|⟨z,uz,zx,zy⟩⟩ := arc.mp l
  · exact e _ _ (into _ _ _ _ hx) (into _ _ _ _ hy) d
  have i : cell G U z ⊆ liftSide G U P Q :=
    lifted ⟨x,hx,zx⟩ (good z uz x hx y hy ne zx zy)
  exact (same_hue c e (into _ _ _ _ hx) i zx uz).symm.trans
    (same_hue c e (into _ _ _ _ hy) i zy uz)

lemma no_empty (G : V → Finset V) (U : Finset V) (z : V) : ¬sees G U z ∅ := by simp [sees]

lemma front_count (thin : Thin G k) (ca : conn G A) (pr : P ⊆ R)
    (ar : Disjoint A R) (au : Disjoint A U) (ur : Disjoint U R)
    (cp : conn (torso G R U) P) (ex : ∀ x ∈ R, x ∉ P → adj G A x) :
    (front (torso G R U) R P).card ≤ k := by
  have c : conn G (liftSide G U P ∅) :=
    lift_conn cp fun z _ _ _ _ _ _ _ _ => no_empty G U z
  have d := (disjoint_union_right.mpr ⟨ar.mono_right pr,au⟩).mono_right (through G U P ∅)
  apply thin _ _ _ ca c d
  intro x hx
  obtain ⟨xr,nx,y,yp,e⟩ := mem_front.mp hx
  have n : x ∉ liftSide G U P ∅ := fun j =>
    (mem_union.mp (through G U P ∅ j)).elim nx (disjoint_left.mp ur.symm xr)
  refine ⟨disjoint_left.mp ar.symm xr,n,ex x xr nx,?_⟩
  rcases (arc.mp e).2.2.2 with t|⟨z,_,zy,zx⟩
  · exact ⟨y,into _ _ _ _ yp,t⟩
  obtain ⟨u,hu,e'⟩ := zx
  exact ⟨u,lifted ⟨y,yp,zy⟩ (no_empty G U z) hu,e'⟩


lemma closed_reach (sym : Sym G) (c : conn G X) (m : x ∈ P) (a : x ∈ X)
    (stop : ∀ u ∈ P, ∀ v ∈ G u, v ∈ X → v ∈ P) : X ⊆ P := by
  intro v hv
  let f : V → Bool := fun z => decide (z ∈ P)
  have e (u v) (hu : u ∈ X) (h : v ∈ X) (g : v ∈ G u) : f u = f v := by
    have i : u ∈ P ↔ v ∈ P := ⟨fun w => stop _ w _ g h,
      fun w => stop _ w _ ((sym _ _).mp g) hu⟩
    simp [f,i]
  simpa [f,m] using c f e x v a hv

lemma t_reach (sym : Sym G) (c : conn G (R ∪ U)) (p : P ⊆ R) (np : P.Nonempty)
    (stop : ∀ v ∈ R, adj (torso G R U) P v → v ∈ P) (d : Disjoint U R) : R ⊆ P := by
  obtain ⟨a,ha⟩ := np
  have g : R ∪ U ⊆ liftSide G U P ∅ := by
    refine closed_reach sym c (into _ _ _ _ ha) (mem_union_left _ (p ha)) ?_
    intro x hx y e hy
    rcases mem_lift.mp hx with t|⟨xu,s,_⟩
    · rcases mem_union.mp hy with w|w
      · by_cases ne : x = y
        · exact into _ _ _ _ (ne ▸ t)
        exact into _ _ _ _ (stop _ w ⟨x,t,t_edge (p t) w ne e⟩)
      exact mem_lift.mpr (.inr ⟨w,⟨x,t,hits_edge w ((sym _ _).mp e)⟩,no_empty _ _ _⟩)
    · rcases mem_union.mp hy with w|w
      · obtain ⟨z,hz,t⟩ := s
        by_cases ne : z = y
        · exact into _ _ _ _ (ne ▸ hz)
        exact into _ _ _ _ (stop _ w ⟨z,hz,t_clique (p hz) w ne xu t (hits_edge xu e)⟩)
      have b := cell_mem G w
      rw [← cell_edge xu w e] at b
      exact lifted s (no_empty _ _ _) b
  intro y hy
  exact (mem_union.mp (through _ _ _ _ (g (mem_union_left _ hy)))).resolve_right
    (disjoint_left.mp d.symm hy)

end Cover.Voltage.Slabs
end

