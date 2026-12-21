import BinEntropy

noncomputable section
open Finset Real
namespace Mass.Info

/-- A finite law obtained by discretizing (0,1] at the given right endpoints. -/
structure Cuts (S : Finset ℝ) (p : ℝ → ℝ) : Prop where
  law : OnSet S p
  pos : ∀ t ∈ S, 0 < p t
  range : ∀ t ∈ S, 0 < t ∧ t ≤ 1
  cdf : ∀ t ∈ S, ∑ x ∈ S.filter (· ≤ t), p x = t

theorem cutWeights (S : Finset ℝ) (h : ∀ x ∈ S, 0 < x) :
    ∃ p : ℝ → ℝ, (∀ x ∈ S, 0 < p x) ∧ (∀ x ∉ S, p x = 0) ∧
      ∀ t ∈ S, ∑ x ∈ S.filter (· ≤ t), p x = t := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a S ha ih =>
    obtain ⟨p,pos,off,cdf⟩ := ih (fun x hx => h _ (mem_insert_of_mem hx))
    have no : a ∉ S := fun t => lt_irrefl a (ha a t)
    have lt : ∑ x ∈ S, p x < a := by
      by_cases ne : S.Nonempty
      · have e := cdf _ (S.max'_mem ne)
        rw [filter_true_of_mem (fun i hi => le_max' S i hi)] at e
        exact e.trans_lt (ha _ (max'_mem _ _))
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      exact h _ (mem_insert_self _ _)
    let q (x : ℝ) := if x = a then a - ∑ y ∈ S, p y else p x
    have eq (x) (hx : x ∈ S) : q x = p x := if_neg (by rintro rfl; contradiction)
    refine ⟨q,fun x hx => ?_,fun x hx => ?_,fun t ht => ?_⟩
    · rcases mem_insert.mp hx with rfl|m
      · simp [q,lt]
      rw [eq _ m]; exact pos _ m
    · simp only [mem_insert,not_or] at hx
      simp [q,hx.1,off _ hx.2]
    rcases mem_insert.mp ht with rfl|m
    · rw [filter_insert,if_pos le_rfl,filter_true_of_mem (fun i hi => (ha i hi).le),
        sum_insert no,sum_congr rfl eq]
      simp [q]
    rw [filter_insert,if_neg (not_le.mpr (ha _ m))]
    exact (sum_congr rfl (fun x hx => eq x (mem_filter.mp hx).1)).trans (cdf _ m)

theorem cuts (C : Finset ℝ) :
    ∃ (S : Finset ℝ) (p : ℝ → ℝ), Cuts S p ∧
      ∀ c ∈ C, 0 ≤ c → c ≤ 1 → ∑ x ∈ S.filter (· ≤ c), p x = c := by
  classical
  let S := insert (1:ℝ) (C.filter (fun x => 0 < x ∧ x ≤ 1))
  have rng (t) (ht : t ∈ S) : 0 < t ∧ t ≤ 1 := by
    rcases mem_insert.mp ht with rfl|h
    · norm_num
    exact (mem_filter.mp h).2
  obtain ⟨p,pos,off,cdf⟩ := cutWeights S (fun t ht => (rng _ ht).1)
  have norm := cdf 1 (mem_insert_self _ _)
  rw [filter_true_of_mem (fun t ht => (rng _ ht).2)] at norm
  refine ⟨S,p,⟨⟨fun x => ?_,off,norm⟩,pos,rng,cdf⟩,?_⟩
  · by_cases h : x ∈ S
    · exact (pos _ h).le
    exact (off x h).ge
  intro c hc lo hi
  rcases lo.eq_or_lt with e|lt
  · subst c
    exact sum_eq_zero fun x hx => False.elim
      ((rng x (mem_filter.mp hx).1).1.not_ge (mem_filter.mp hx).2)
  exact cdf _ (mem_insert_of_mem (mem_filter.mpr ⟨hc,lt,hi⟩))

variable {α : Type} {B : Finset α} {p : α → ℝ} {S : Finset ℝ} {u : ℝ → ℝ}

/-- A scalar cumulative distribution function. -/
def cdf (B : Finset α) (p : α → ℝ) (g : α → ℤ) (k : ℤ) :=
  ∑ x ∈ B.filter (fun x => g x ≤ k), p x

theorem cdfBase (hp : OnSet B p) (g : α → ℤ) (k : ℤ) :
    0 ≤ cdf B p g k ∧ cdf B p g k ≤ 1 :=
  ⟨sum_nonneg (fun _ _ => hp.nn _),(sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i _ _ => hp.nn i)).trans hp.norm.le⟩

theorem cdfMono (hp : OnSet B p) (g : α → ℤ) : Monotone (cdf B p g) :=
  fun _ _ le => sum_le_sum_of_subset_of_nonneg (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 le⟩)
    (fun _ _ _ => hp.nn _)

theorem cdfDiff (B : Finset α) (p : α → ℝ) (g : α → ℤ) (k : ℤ) :
    cdf B p g k - cdf B p g (k-1) = push B p g k := by
  rw [cdf,cdf,push,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem cdfTop (hp : OnSet B p) (g : α → ℤ) :
    ∃ y ∈ B.image g, cdf B p g y = 1 := by
  have ne : B.Nonempty := by
    by_contra e
    have a := hp.norm
    simp [not_nonempty_iff_eq_empty.mp e] at a
  let M := (B.image g).max' (ne.image _)
  exact ⟨M,max'_mem _ _,(congrArg (fun S => ∑ x ∈ S, p x) (filter_true_of_mem
    (fun i hi => show g i ≤ M from le_max' _ _ (mem_image_of_mem _ hi)))).trans hp.norm⟩


theorem cdfPoint (_hp : OnSet B p) (g : α → ℤ) (k : ℤ) (h : 0 < cdf B p g k) :
    ∃ y ∈ B.image g, y ≤ k ∧ cdf B p g k = cdf B p g y := by
  let T := B.filter fun i => g i ≤ k
  have ne : T.Nonempty := by
    by_contra e
    exact h.ne' (sum_eq_zero fun x hx => False.elim (e ⟨x,hx⟩))
  obtain ⟨x,hx,max⟩ := exists_max_image T g ne
  have eq : T = B.filter fun i => g i ≤ g x := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,max i hi⟩,fun hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans (mem_filter.mp hx).2⟩⟩
  exact ⟨g x,mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2,
    congrArg (fun U => ∑ i ∈ U, p i) eq⟩

theorem quantile (hp : OnSet B p) (g : α → ℤ) (c : Cuts S u)
    (good : ∀ y ∈ B.image g, ∑ t ∈ S.filter (· ≤ cdf B p g y), u t = cdf B p g y) :
    ∃ k : ℝ → ℤ, MonotoneOn k S ∧ push S u k = push B p g := by
  classical
  let T (s : ℝ) := (B.image g).filter fun y => s ≤ cdf B p g y
  have ne (s) (hs : s ∈ S) : (T s).Nonempty := by
    obtain ⟨y,hy,e⟩ := cdfTop hp g
    exact ⟨y,mem_filter.mpr ⟨hy,(c.range s hs).2.trans_eq e.symm⟩⟩
  let k (s : ℝ) := if h : s ∈ S then (T s).min' (ne s h) else 0
  have mem (s) (hs : s ∈ S) : k s ∈ T s := by
    rw [show k s = _ from dif_pos hs]; exact min'_mem _ _
  have le (s) (hs : s ∈ S) (y : ℤ) : k s ≤ y ↔ s ≤ cdf B p g y := by
    refine ⟨fun t => (mem_filter.mp (mem _ hs)).2.trans (cdfMono hp g t),fun h => ?_⟩
    obtain ⟨z,hz,t,e⟩ := cdfPoint hp g y ((c.range _ hs).1.trans_le h)
    rw [show k s = _ from dif_pos hs]
    exact (min'_le _ z (mem_filter.mpr ⟨hz,h.trans_eq e⟩)).trans t
  refine ⟨k,fun i hi j hj h => (le _ hi _).mpr
    (h.trans (mem_filter.mp (mem _ hj)).2),?_⟩
  have eq (y) : cdf S u k y = cdf B p g y := by
    have e : S.filter (fun s => k s ≤ y) = S.filter (· ≤ cdf B p g y) :=
      filter_congr fun s hs => le s hs y
    rw [cdf,e]
    rcases (cdfBase hp g y).1.eq_or_lt with z|pos
    · rw [← z]
      exact sum_eq_zero fun x hx => False.elim
        ((c.range x (mem_filter.mp hx).1).1.not_ge (mem_filter.mp hx).2)
    obtain ⟨z,hz,_,t⟩ := cdfPoint hp g y pos
    rw [t]; exact good _ hz
  funext y
  rw [← cdfDiff,← cdfDiff,eq,eq]

theorem commonQuantile {ι : Type} (A : Finset ι) (B : Finset α) (p : ι → α → ℝ)
    (hp : ∀ a ∈ A, OnSet B (p a)) (g : α → ℤ) :
    ∃ (S : Finset ℝ) (u : ℝ → ℝ) (k : ι → ℝ → ℤ), Cuts S u ∧
      ∀ a ∈ A, MonotoneOn (k a) S ∧ push S u (k a) = push B (p a) g := by
  classical
  let C := A.biUnion fun a => (B.image g).image (cdf B (p a) g)
  obtain ⟨S,u,c,h⟩ := cuts C
  choose! k hk using fun a ha => quantile (hp a ha) g c
    (fun y hy => h _ (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hy⟩)
      (cdfBase (hp a ha) g y).1 (cdfBase (hp a ha) g y).2)
  exact ⟨S,u,k,c,hk⟩
end Mass.Info
