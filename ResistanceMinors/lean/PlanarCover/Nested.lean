module
public import PlanarCover.Activate
/-! Nested growth from opposite poles. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G H : V → Finset V}
variable {A B R S T X Y P Q : Finset V} {k p : ℕ}

def basin (G : V → Finset V) (p : ℕ) (A B : Finset V) := spread G p B Aᶜ
def reserve (G : V → Finset V) (p : ℕ) (A B : Finset V) := A ∪ (basin G p A B \ B)
def track (G : V → Finset V) (p : ℕ) (A B : Finset V) := spread G p A (reserve G p A B)
def kernel (G : V → Finset V) (p : ℕ) (A B : Finset V) := track G p A B \ A

lemma basin_out (d : Disjoint A B) : Disjoint A (basin G p A B) := by
  have s : B ⊆ Aᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp d.symm h)
  exact disjoint_left.mpr fun _ h g => mem_compl.mp (spread_sub G p s g) h

lemma basin_rev (h : A ⊆ P) : basin G p P B ⊆ basin G p A B :=
  grow_mono (fun _ => Subset.rfl) Subset.rfl (compl_subset_compl.mpr h)

lemma track_mono (s : Subgraph G H) : track G p A B ⊆ track H p A B :=
  grow_mono s Subset.rfl (union_subset_union Subset.rfl
    (sdiff_subset_sdiff (grow_mono s Subset.rfl Subset.rfl) Subset.rfl))

lemma kernel_mono (s : Subgraph G H) : kernel G p A B ⊆ kernel H p A B :=
  sdiff_subset_sdiff (track_mono s) Subset.rfl

lemma track_seed (G : V → Finset V) (p : ℕ) (A B : Finset V) : A ⊆ track G p A B :=
  seed _ _ _ _

lemma track_sub (G : V → Finset V) (p : ℕ) (A B : Finset V) :
    track G p A B ⊆ reserve G p A B := spread_sub _ _ subset_union_left

lemma track_out (G : V → Finset V) (p : ℕ) (d : Disjoint A B) :
    Disjoint (track G p A B) B := by
  apply (disjoint_union_left.mpr ⟨d,sdiff_disjoint⟩).mono_left
  exact track_sub G p A B

lemma kernel_sub (G : V → Finset V) (p : ℕ) (A B : Finset V) :
    kernel G p A B ⊆ basin G p A B \ B := by
  intro x h
  obtain ⟨t,n⟩ := mem_sdiff.mp h
  exact (mem_union.mp (track_sub _ _ _ _ t)).resolve_left n

lemma basin_weak {x : V} (n : x ∉ P) (m : x ∉ basin G p P B) :
    (G x ∩ basin G p P B).card ≤ p :=
  (stopped (mem_compl.mpr n) m).2.le

lemma rich_contacts (sym : Sym G) (th : Thin G k) (pos : 3 ≤ p)
    (c : conn G B) (nb : B.Nonempty) (a : conn G A) (d : Disjoint A X)
    {r : V → ℕ} (grow : Growth G p B X r)
    (few : ∀ x ∈ X, x ∉ B → (G x ∩ A).card ≤ p) :
    total G (tag (X \ B) A) ≤ 2*(5*k:ℕ)*p := by
  classical
  let M := (X \ B).filter (adj G A)
  have size : M.card ≤ 5*k :=
    grow.frontier sym th pos c nb a d (filter_subset _ _) (fun _ e => (mem_filter.mp e).2)
  have bd : total G (fee (X \ B) A) ≤ total G (fee M A) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y e => ?_
    unfold fee
    split
    next h =>
      have t : x ∈ M := mem_filter.mpr ⟨h.1,y,h.2,(sym _ _).mp e⟩
      rw [if_pos ⟨t,h.2⟩]
    next => split <;> norm_num
  have w : total G (fee M A) ≤ (↑(5*k:ℕ):ℚ)*p := by
    apply amount _ size
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact few _ u v
  linarith only [count_fee sym (X \ B) A,bd,w]

lemma direct_split (no : ¬Touch G P B) (sym : Sym G) (T : Finset V) :
    total G (tag S T) ≤ total G (tag (S \ P) T) + total G (tag (T \ B) P) := by
  have f (x y) (ex : y ∈ G x) (i : x ∈ S) (j : y ∈ T) :
      x ∈ S \ P ∧ y ∈ T ∨ y ∈ T \ B ∧ x ∈ P := by
    by_cases h : x ∈ P
    · exact .inr ⟨mem_sdiff.mpr ⟨j,fun z => no ⟨x,h,y,z,ex⟩⟩,h⟩
    · exact .inl ⟨mem_sdiff.mpr ⟨i,h⟩,j⟩
  unfold total
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y e => ?_
  have g := f _ _ e
  have h := f _ _ ((sym _ _).mp e)
  unfold tag
  split_ifs <;> first | norm_num; done | grind

def Price (G : V → Finset V) (A B : Finset V) (q : ℚ) :=
  ∃ f, Fixed A B f ∧ E G f ≤ q

theorem inactive (cl : Clean G) (th : Thin G k) (pos : 3 ≤ p) (ca : conn G A)
    (na : A.Nonempty) (cb : conn G B) (nb : B.Nonempty) (d : Disjoint A B)
    (no : ¬Touch G (track G p A B) B) : Price G A B (46*p*k) := by
  let P := track G p A B
  let T := basin G p P B
  let S := basin G p T P
  have sym := cl.2
  have tp : 0 < p := by omega
  have ap : A ⊆ P := track_seed _ _ _ _
  have bt : B ⊆ T := seed _ _ _ _
  have ps : P ⊆ S := seed _ _ _ _
  have cp : conn G P := (grows _ _ _ _).connected sym tp ca
  have gt := grows G p B Pᶜ
  have gs := grows G p P Tᶜ
  have ct : conn G T := gt.connected sym tp cb
  have cs : conn G S := gs.connected sym tp cp
  have pt : Disjoint P T := basin_out (track_out G p d)
  have ts : Disjoint T S := basin_out pt.symm
  have i : ∀ x ∈ T, x ∉ B → (G x ∩ P).card ≤ p := by
    intro x t u
    have h : x ∈ reserve G p A B :=
      mem_union_right _ (mem_sdiff.mpr ⟨basin_rev ap t,u⟩)
    exact (stopped h (disjoint_left.mp pt.symm t)).2.le
  have j : ∀ x ∈ S, x ∉ P → (G x ∩ T).card ≤ p :=
    fun _ s h => basin_weak h (disjoint_left.mp ts.symm s)
  have a := rich_contacts sym th pos cb nb cp pt gt i
  have b := rich_contacts sym th pos cp (na.mono ap) ct ts gs j
  have w := direct_split (S := S) no sym T
  obtain ⟨f,fixed,h⟩ := sparse_side cl th cs ct (nb.mono bt) ts.symm tp
    (fun _ n t => basin_weak t n)
  refine ⟨f,⟨fun _ t => fixed.one _ (ps (ap t)),fun _ t => fixed.zero _ (bt t),
    fixed.range⟩,?_⟩
  have eq : total G (free S T f) = E G f - total G (tag S T) := by
    simp only [total,E,free,sum_sub_distrib]
  push_cast at a b
  change total G (free S T f) ≤ 26*p*k at h
  change total G (tag (T \ B) P) ≤ _ at a
  change total G (tag (S \ P) T) ≤ _ at b
  linarith only [eq,w,a,b,h]

end Cover.Voltage.Slabs
end

