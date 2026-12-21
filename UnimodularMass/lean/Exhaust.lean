import BoundedMeans
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}

theorem enclose (box : ∀ i, allowed (I i))
    {B : Finset (Vec n)} (ne : B.Nonempty) (hs : ∀ x ∈ B, ∀ i, x i ∈ I i) :
    ∃ l u, inside I l u ∧ B ⊆ Icc l u := by
  choose L hl low using fun i : Fin n => exists_min_image B (fun x => x i) ne
  choose R hr high using fun i : Fin n => exists_max_image B (fun x => x i) ne
  exact ⟨fun i => L i i,fun i => R i i,
    fun i => (connected (box i)).out (hs _ (hl i) _) (hs _ (hr i) _),
    fun x hx => mem_Icc.mpr ⟨fun i => low i x hx,fun i => high i x hx⟩⟩

structure Exhausts (I : Fin n → Set ℤ) (T : Set (Vec n)) (l u : ℕ → Vec n) : Prop where
  sub : ∀ k, inside I (l k) (u k)
  full : ∀ k, ∀ x ∈ T, x ∈ Icc (l k) (u k)
  covers : ∀ a d, inside I a d → ∀ᶠ k in atTop, Icc a d ⊆ Icc (l k) (u k)

theorem exhaustion (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    ∃ l u, Exhausts I (points A I b) l u := by
  classical
  obtain ⟨D,cofinal⟩ := exists_seq_tendsto (atTop : Filter (Finset (Vec n)))
  let B (k) := fin.toFinset ∪ (D k).filter (fun x => ∀ i, x i ∈ I i)
  have sub (k) : fin.toFinset ⊆ B k := subset_union_left
  have supp (k) (x) (hx : x ∈ B k) : ∀ i, x i ∈ I i := by
    rcases mem_union.mp hx with e|e
    · exact (fin.mem_toFinset.mp e).1
    exact (mem_filter.mp e).2
  obtain ⟨x,hx⟩ := ne
  choose l u inc contained using fun k =>
    enclose box ⟨x,sub k (fin.mem_toFinset.mpr hx)⟩ (supp k)
  refine ⟨l,u,inc,fun k y hy => contained k (sub k (fin.mem_toFinset.mpr hy)),
    fun a d e => ?_⟩
  filter_upwards [cofinal.eventually (eventually_ge_atTop (Icc a d : Finset (Vec n)))]
    with k hk y hy
  exact contained k (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hk hy,
    fun i => e i ⟨(mem_Icc.mp hy).1 i,(mem_Icc.mp hy).2 i⟩⟩)))

structure Peak (A : Mat r n) (I : Fin n → Set ℤ) (b : Vec r) (l u : Vec n)
    (P : Fin n → Law) : Prop where
  mem : joint P ∈ projected A l u b
  cen : Central A P b
  max : IsMaxOn entropy (projected A l u b) (joint P)
  flat : ∀ x ∈ points A I b, joint P x = exp (-entropy (joint P))

theorem finitePeak (tu : A.IsTotallyUnimodular)
    {l u : Vec n} (full : ∀ x ∈ points A I b, x ∈ Icc l u)
    (ne : (points A I b).Nonempty) : ∃ P, Peak A I b l u P := by
  obtain ⟨x,hx⟩ := ne
  have mem (y) (hy : y ∈ points A I b) : y ∈ fiber A (Icc l u) b :=
    mem_filter.mpr ⟨full _ hy,hy.2⟩
  obtain ⟨P,G,hp,c,m,e,f,_⟩ := optimalCount tu ⟨x,mem _ hx⟩
  refine ⟨P,hp,c,?_,fun y hy => ?_⟩
  · intro q hq
    change entropy q ≤ entropy (joint P)
    rw [entOnSet hq.1,entOnSet hp.1]
    exact m hq
  rw [entOnSet hp.1,e]
  exact f y (mem y hy)

end Mass.Rays
