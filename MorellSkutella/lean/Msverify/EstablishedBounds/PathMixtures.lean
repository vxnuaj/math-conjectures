/- Unnumbered claims in archive/reports/REPORT.md §5. -/
import Msverify.EstablishedBounds.SpliceDAG
import Msverify.EstablishedBounds.Separation

namespace Msverify.EstablishedBounds.PathMixtures
open Splice

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {k : ℕ} [NeZero k] {t : Fin k → V} {d : Fin k → ℝ}

noncomputable def Polytope (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ) :=
  ∃ g : Fin k → A → ℝ,
    (∀ i, g i ∈ convexHull ℝ ((fun p : DirectedPath u v s (t i) =>
      fun a => (p.flow a : ℝ)) '' { _q | True })) ∧
    ∀ a, ∑ i, d i * g i a = x a

omit [NeZero k] in
theorem exact_set {x : A → ℝ} (ha : C1.Acyclic u v) (hi : Function.Injective t)
    (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) :
    C1.EquationOne u v s t d x ↔ Polytope u v s t d x := by
  rw [C1.equationOne_iff hi ht]
  constructor
  · intro hx
    obtain ⟨w,hw,eq⟩ := mixture_of_fractional u v ((C1.ranked_iff_acyclic _ _).mpr ha) ht hd hx
    refine ⟨fun i a => ∑ p, w i p * ((p.flow a : ℤ) : ℝ), fun i => ?_,fun a => ?_⟩
    · exact (route_hull_iff_weights (fun p : DirectedPath u v s (t i) => fun a => (p.flow a : ℝ)) (fun _ => True) _).mpr ⟨w i,hw.1 i,hw.2 i,fun _ _ => trivial,fun _ => rfl⟩
    · specialize eq a
      unfold familyFractionalLoad at eq
      simp_rw [pathUse] at eq
      exact eq
  · rintro ⟨g,hg,e⟩
    have hw i := (route_hull_iff_weights (fun p : DirectedPath u v s (t i) => fun a => (p.flow a : ℝ)) (fun _ => True) (g i)).mp (hg i)
    choose w hn hs _ h using hw
    have hf := fractional_of_mixture u v (w := w) hd ⟨hn,hs⟩
    convert hf using 1
    funext a
    unfold familyFractionalLoad
    simp_rw [pathUse,h]
    exact (e a).symm

noncomputable def Net (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) :=
  ∀ x, Polytope u v s t d x → ∃ p : Routing u v s t, ∀ a,
    |routingLoad u v d p a - x a| ≤ C1.largest d

theorem net_iff (ha : C1.Acyclic u v) (hi : Function.Injective t)
    (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) :
    Net u v s t d ↔ ∀ x, C1.EquationOne u v s t d x → C1.Good u v s t d x := by
  unfold Net C1.Good
  simp_rw [exact_set ha hi ht hd]
  refine forall_congr' fun x => imp_congr_right fun _ => exists_congr fun p =>
    forall_congr' fun a => ?_
  rw [abs_le]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

section Binary

variable (p : ∀ i, Bool → DirectedPath u v s (t i))

noncomputable def value (z : Bool) : ℝ := if z then 1 else 0

noncomputable def split (d : Fin k → ℝ) (l : Fin k → ℝ) (a : A) :=
  ∑ i, d i * ((1 - l i) * ((p i false).flow a : ℝ) + l i * ((p i true).flow a : ℝ))

noncomputable def signed (d : Fin k → ℝ) (a : A) (i : Fin k) :=
  d i * (((p i true).flow a : ℝ) - (p i false).flow a)

omit [Fintype V] [Fintype A] [NeZero k] [DecidableEq V] in
theorem sign (i : Fin k) (a : A) :
    (p i true).flow a - (p i false).flow a ∈ ({-1,0,1} : Finset ℤ) := by
  rcases (p i true).flow_eq_zero_or_one a with e|e <;>
    rcases (p i false).flow_eq_zero_or_one a with f|f <;> rw [e,f] <;> decide

omit [Fintype V] [Fintype A] [NeZero k] [DecidableEq V] in
theorem difference (z : Fin k → Bool) (l : Fin k → ℝ) (a : A) :
    routingLoad u v d (fun i => p i (z i)) a - split p d l a =
      ∑ i, signed p d a i * (value (z i) - l i) := by
  rw [routingLoad,split,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases z i <;> simp [value,signed] <;> ring

noncomputable def Binary (d : Fin k → ℝ) :=
  ∀ l : Fin k → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 1) →
    ∃ z : Fin k → Bool, ∀ a,
      |∑ i, signed p d a i * (value (z i) - l i)| ≤ C1.largest d

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem designated :
    Binary p d ↔ ∀ l : Fin k → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 1) →
    ∃ z : Fin k → Bool, ∀ a,
      |routingLoad u v d (fun i => p i (z i)) a - split p d l a| ≤ C1.largest d := by
  simp_rw [difference]
  rfl

variable (e : ∀ i, Bool ≃ DirectedPath u v s (t i))

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem segment (i : Fin k) (g : A → ℝ) :
    (g ∈ convexHull ℝ ((fun p : DirectedPath u v s (t i) =>
      fun a => (p.flow a : ℝ)) '' { _p | True })) ↔
    ∃ l : ℝ, (0 ≤ l ∧ l ≤ 1) ∧ ∀ a, (1-l)*((e i false).flow a : ℝ) +
      l*((e i true).flow a : ℝ) = g a := by
  have eq : (fun p : DirectedPath u v s (t i) => fun a => (p.flow a : ℝ)) '' { _p | True } =
      (fun b : Bool => fun a => ((e i b).flow a : ℝ)) '' { _b | True } := by
    ext y
    constructor
    · rintro ⟨p,_,rfl⟩
      obtain ⟨b,rfl⟩ := (e i).surjective p
      exact ⟨b,trivial,rfl⟩
    · rintro ⟨b,_,rfl⟩
      exact ⟨e i b,trivial,rfl⟩
  rw [eq,route_hull_iff_weights]
  constructor
  · rintro ⟨w,hw,hs,_,hg⟩
    rw [Fintype.sum_bool] at hs
    refine ⟨w true,⟨hw _,by linarith [hw false]⟩,fun a => ?_⟩
    specialize hg a
    rw [Fintype.sum_bool] at hg
    rw [show 1-w true = w false by linarith,add_comm]
    exact hg
  · rintro ⟨l,⟨hl,hu⟩,hg⟩
    refine ⟨fun b => if b then l else 1-l,fun b => ?_,?_,fun _ _ => trivial,fun a => ?_⟩
    · cases b <;> simp [hl,sub_nonneg.mpr hu]
    · simp
    · simpa [Fintype.sum_bool,add_comm] using hg a

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem segments (x : A → ℝ) :
    Polytope u v s t d x ↔
    ∃ l : Fin k → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 1) ∧ split (fun i => e i) d l = x := by
  constructor
  · rintro ⟨g,hg,eq⟩
    choose l hl he using fun i => (segment e i _).mp (hg i)
    refine ⟨l,hl,funext fun a => ?_⟩
    unfold split
    simp_rw [he]
    exact eq a
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,fun i => (segment e i _).mpr ⟨l i,hl i,fun _ => rfl⟩,fun _ => rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem two_paths :
    Binary (fun i => e i) d ↔ Net u v s t d := by
  rw [designated]
  constructor
  · intro h x hx
    obtain ⟨l,hl,rfl⟩ := (segments e _).mp hx
    obtain ⟨z,hz⟩ := h l hl
    exact ⟨_,hz⟩
  · intro h l hl
    obtain ⟨r,hr⟩ := h _ ((segments e _).mpr ⟨l,hl,rfl⟩)
    refine ⟨fun i => (e i).symm (r i),?_⟩
    simpa using hr

theorem binary_iff (ha : C1.Acyclic u v) (hi : Function.Injective t)
    (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) :
    Binary (fun i => e i) d ↔ ∀ x, C1.EquationOne u v s t d x → C1.Good u v s t d x :=
  (two_paths e).trans (net_iff ha hi ht hd)


end Binary

/-- Rows indexed by all subsets, represented as Boolean masks. -/
noncomputable def subsetError (l : Fin k → ℝ) (z r : Fin k → Bool) :=
  ∑ i, if r i then value (z i) - l i else 0

omit [NeZero k] in
theorem lower (z : Fin k → Bool) :
    ∃ r, k / (4:ℝ) ≤ |subsetError (fun _ => 1/2) z r| := by
  let w := fun i => !(z i)
  have diff : subsetError (fun _ => 1/2) z z - subsetError (fun _ => 1/2) z w =
      (k:ℝ) / 2 := by
    rw [subsetError,subsetError,← Finset.sum_sub_distrib]
    calc
      _ = ∑ _i : Fin k, (1:ℝ)/2 := by
        apply Finset.sum_congr rfl
        intro i _
        cases h : z i <;> norm_num [w,h,value]
      _ = _ := by simp; ring
  by_contra! h
  linarith [(abs_lt.mp (h z)).2,(abs_lt.mp (h w)).1]

omit [NeZero k] in
theorem upper (l : Fin k → ℝ) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1) :
    ∃ z, ∀ r, |subsetError l z r| ≤ k / (2:ℝ) := by
  refine ⟨fun i => decide (1/2 ≤ l i),fun r => ?_⟩
  unfold subsetError
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin k, (1:ℝ)/2 := by
      apply Finset.sum_le_sum
      intro i _
      have ⟨hl₀,hl₁⟩ := hl i
      simp only [value,decide_eq_true_eq]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    _ = _ := by simp; ring

theorem five : ¬ ∃ z : Fin 5 → Bool, ∀ r, |subsetError (fun _ => 1/2) z r| ≤ 1 := by
  rintro ⟨z,hz⟩
  obtain ⟨r,h⟩ := lower z
  norm_num at h
  linarith [hz r]

theorem four : ∃ z : Fin 4 → Bool, ∀ r, |subsetError (fun _ => 1/2) z r| ≤ 1 := by
  let z : Fin 4 → Bool := ![false,false,true,true]
  refine ⟨z,fun r => ?_⟩
  rw [subsetError,Fin.sum_univ_four]
  have h0 : value (z 0) = 0 := rfl
  have h1 : value (z 1) = 0 := rfl
  have h2 : value (z 2) = 1 := rfl
  have h3 : value (z 3) = 1 := rfl
  rw [h0,h1,h2,h3]
  split_ifs <;> norm_num


end Msverify.EstablishedBounds.PathMixtures
