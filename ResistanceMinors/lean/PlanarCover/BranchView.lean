module
public import PlanarCover.BranchCount
/-! A connected set restricts to a connected set in a branch with a
virtual edge. Common terminal contacts from other branches are preserved. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five Strip
variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : V → Finset V} {D : W → Finset W} {a b : V} {f : V → W}
    {A B T : Finset W} {u : V} {x : W}

def pre (f : V → W) (A : Finset W) := univ.filter fun x => f x ∈ A
def ran (f : V → W) := univ.image f

omit [DecidableEq V] in
@[simp] lemma mem_pre : u ∈ pre f A ↔ f u ∈ A := by simp [pre]
omit [DecidableEq V] in
@[simp] lemma mem_ran : x ∈ ran f ↔ ∃ v, f v = x := by simp [ran]
omit [DecidableEq V] in
lemma ran_point (f : V → W) (v : V) : f v ∈ ran f := mem_ran.mpr ⟨_,rfl⟩

structure View (G : V → Finset V) (a b : V) (D : W → Finset W) (f : V → W) : Prop where
  inj : Function.Injective f
  sym : Sym D
  inside : ∀ u v, f v ∈ D (f u) → v ∈ aug G a b u
  boundary : ∀ u x, x ∈ D (f u) → x ∉ ran f → u = a ∨ u = b

namespace View
variable (r : View G a b D f)
include r

lemma confined (ca : conn D A) (miss : f a ∉ A ∧ f b ∉ A)
    (p : pre f A ≠ ∅) : A ⊆ ran f := by
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr p
  have step (x y) (hx : x ∈ A) (e : y ∈ D x) (m : x ∈ ran f) : y ∈ ran f := by
    obtain ⟨i,rfl⟩ := mem_ran.mp m
    by_contra out
    rcases r.boundary _ _ e out with rfl|rfl
    · exact miss.1 hx
    · exact miss.2 hx
  intro x hx
  have b := ca (fun y => decide (y ∈ ran f)) (fun u w hu hw e => decide_eq_decide.mpr
    ⟨step _ _ hu e,step _ _ hw ((r.sym _ _).mp e)⟩) (f v) x (mem_pre.mp hv) hx
  exact of_decide_eq_true (b ▸ decide_eq_true (ran_point f v))

lemma restrict (ca : conn D A) : conn (aug G a b) (pre f A) := by
  classical
  intro c eq u v hu hv
  haveI : Nonempty V := ⟨a⟩
  let k := if f a ∈ A then a else b
  let l (x : W) := if x ∈ ran f then c (Function.invFun f x) else c k
  have lv (w) : l (f w) = c w := by
    simp [l,Function.leftInverse_invFun r.inj w]
  have meet (w) (hw : f w ∈ A) (x) (ne : x ∉ ran f) (e : x ∈ D (f w)) : l (f w) = l x := by
    rw [lv,show l x = c k from if_neg ne]
    rcases r.boundary w x e ne with rfl|rfl
    · simp [k,hw]
    · unfold k
      split
      · rename_i h
        exact eq _ _ (mem_pre.mpr hw) (mem_pre.mpr h) (aug_mem.mpr (.inr (.inr ⟨rfl,rfl⟩)))
      · rfl
  have step (x y) (hx : x ∈ A) (hy : y ∈ A) (p : y ∈ D x) : l x = l y := by
    by_cases m : x ∈ ran f
    · obtain ⟨i,rfl⟩ := mem_ran.mp m
      by_cases n : y ∈ ran f
      · obtain ⟨j,rfl⟩ := mem_ran.mp n
        rw [lv,lv]
        exact eq i j (mem_pre.mpr hx) (mem_pre.mpr hy) (r.inside i j p)
      exact meet i hx y n p
    by_cases n : y ∈ ran f
    · obtain ⟨j,rfl⟩ := mem_ran.mp n
      exact (meet j hy x m ((r.sym _ _).mp p)).symm
    simp only [l,if_neg m,if_neg n]
  rw [← lv,← lv v]
  exact ca l step _ _ (mem_pre.mp hu) (mem_pre.mp hv)

lemma contact (ca : conn D A) (p : pre f A ≠ ∅)
    (h : adj D A (f u)) (out : f u ∉ A) : adj (aug G a b) (pre f A) u := by
  obtain ⟨x,hx,e⟩ := h
  by_cases ne : x ∈ ran f
  · obtain ⟨v,rfl⟩ := mem_ran.mp ne
    exact ⟨v,mem_pre.mpr hx,r.inside _ _ e⟩
  have m : f a ∈ A ∨ f b ∈ A := by
    by_contra! l
    exact ne (r.confined ca l p hx)
  rcases r.boundary _ _ ((r.sym _ _).mp e) ne with rfl|rfl
  · exact ⟨b,mem_pre.mpr (m.resolve_left out),aug_mem.mpr (.inr (.inr ⟨rfl,rfl⟩))⟩
  · exact ⟨a,mem_pre.mpr (m.resolve_right out),aug_mem.mpr (.inr (.inl ⟨rfl,rfl⟩))⟩

lemma project (ca : conn D A) (cb : conn D B) (d : Disjoint A B)
    (t : Common D A B T) (p : pre f A ≠ ∅) (q : pre f B ≠ ∅) :
    Disjoint (pre f A) (pre f B) ∧ Common (aug G a b) (pre f A) (pre f B) (pre f T) := by
  refine ⟨disjoint_left.mpr (fun i u v => disjoint_left.mp d (mem_pre.mp u) (mem_pre.mp v)),?_⟩
  intro x hx
  obtain ⟨w,z,h,e⟩ := t _ (mem_pre.mp hx)
  exact ⟨fun g => w (mem_pre.mp g),fun g => z (mem_pre.mp g),r.contact ca p h w,r.contact cb q e z⟩

lemma through {k s : ℕ} (l : Limits G a b k s) (ca : conn D A) (cb : conn D B)
    (d : Disjoint A B) (t : Common D A B T) (z : Split (f a) (f b) A B) :
    (pre f T).card ≤ s := by
  have w : Split a b (pre f A) (pre f B) := by simpa [Split] using z
  have p : (pre f A).Nonempty := by rcases w with w|w <;> exact ⟨_,w.1⟩
  have q : (pre f B).Nonempty := by rcases w with w|w <;> exact ⟨_,w.2⟩
  obtain ⟨g,u⟩ := r.project ca cb d t p.ne_empty q.ne_empty
  exact l.split _ _ _ (r.restrict ca) (r.restrict cb) g u w

omit r [DecidableEq V] in
lemma size {X : Finset W} (h : X ⊆ ran f) : X.card ≤ (pre f X).card := by
  have s : X ⊆ (pre f X).image f := by
    intro x hx
    obtain ⟨v,rfl⟩ := mem_ran.mp (h hx)
    exact mem_image.mpr ⟨v,mem_pre.mpr hx,rfl⟩
  exact (card_le_card s).trans card_image_le

lemma one_side {k s : ℕ} (l : Limits G a b k s) (two : 2 ≤ k)
    (ca : conn D A) (cb : conn D B) (d : Disjoint A B) (t : Common D A B T)
    (miss : f a ∉ A ∧ f b ∉ A) (p : pre f A ≠ ∅) : T.card ≤ k := by
  have sub := r.confined ca miss p
  have inside : T ⊆ ran f := by
    intro x hx
    obtain ⟨y,hy,e⟩ := (t _ hx).2.2.1
    obtain ⟨i,rfl⟩ := mem_ran.mp (sub hy)
    by_contra out
    rcases r.boundary _ _ e out with rfl|rfl
    · exact miss.1 hy
    · exact miss.2 hy
  by_cases empty : pre f B = ∅
  · have few : T ⊆ {f a,f b} := by
      intro x hx
      obtain ⟨v,rfl⟩ := mem_ran.mp (inside hx)
      obtain ⟨y,hy,e⟩ := (t _ hx).2.2.2
      have out : y ∉ ran f := by
        intro e'
        obtain ⟨u,rfl⟩ := mem_ran.mp e'
        have z : u ∈ pre f B := mem_pre.mpr hy
        simp [empty] at z
      rcases r.boundary _ _ ((r.sym _ _).mp e) out with rfl|rfl <;> simp
    exact (card_le_card few).trans ((card_insert_le _ _).trans (by simpa using two))
  obtain ⟨g,u⟩ := r.project ca cb d t p empty
  exact (size inside).trans (l.global _ _ _ (r.restrict ca) (r.restrict cb) g u)

end View

end Cover.Voltage.Parallel
end
