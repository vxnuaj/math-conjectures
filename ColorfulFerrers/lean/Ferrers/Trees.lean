import Ferrers.Recursion

noncomputable section
open Finset
open scoped Classical
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev Ridge (V : I → Type) := (i : I) × ((j : {k // k ≠ i}) → V j.val)

/-- Unsigned boundary. A choice of orientation changes only row signs. -/
def col (R : Type) [Zero R] [One R] (x : Point V) : Ridge V → R :=
  fun l => if Law.line l.1 x = l.2 then 1 else 0

def Tree (T : Finset (Point V)) :=
  LinearIndependent ℚ (fun x : T => col ℚ x.val) ∧
  Submodule.span ℚ (col ℚ '' (T : Set (Point V))) = Submodule.span ℚ (Set.range (col (V := V) ℚ))

def index (T : Finset (Point V)) :=
  (Submodule.span ℤ (col ℤ '' (T : Set (Point V)))).toAddSubgroup.relIndex
    (Submodule.span ℤ (Set.range (col (V := V) ℤ))).toAddSubgroup

def mass (w : ∀ i, V i → ℝ) (P : Rel V) : ℝ :=
  ∑ T : Finset (Point V), if Tree T ∧ ∀ x ∈ T, ¬ P x then
    (index T : ℝ)^2 * ∏ x ∈ T, ∏ i, w i (x i) else 0

omit [∀ i, Fintype (V i)] in
theorem Tree.hits {T : Finset (Point V)} (h : Tree T) (i : I) (x : Point V) :
    ∃ y ∈ T, Law.line i y = Law.line i x := by
  by_contra! miss
  let f : (Ridge V → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj ⟨i,Law.line i x⟩
  have le : Submodule.span ℚ (col ℚ '' (T : Set (Point V))) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change col ℚ y ⟨i,Law.line i x⟩ = 0
    simp [col, miss y hy]
  rw [h.2] at le
  have bad := le (Submodule.subset_span (Set.mem_range_self x))
  change col ℚ x ⟨i,Law.line i x⟩ = 0 at bad
  simp [col] at bad

def normal [∀ i, Nonempty (V i)] (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) : Law V where
  p i a := w i a / ∑ b, w i b
  pos i a := div_pos (hw i a) (sum_pos (fun b _ => hw i b) univ_nonempty)
  total i := by
    rw [← sum_div, div_self (sum_pos (fun b _ => hw i b) univ_nonempty).ne']

def grid (o : Point V) (s : Finset I) :=
  univ.filter fun x : Point V => ∀ i, i ∉ s → x i = o i

def density (p : Law V) (o : Point V) (s : Finset I) (P : Rel V) : ℝ :=
  ∏ i ∈ s, ∏ l ∈ (grid o s).image (Law.line i),
    ∑ x ∈ grid o s, if Law.line i x = l ∧ ¬P x then p.p i (x i) else 0

def minor (p : Law V) (o : Point V) (s : Finset I) (P : Rel V) : ℝ :=
  (p.gram s (fun x : (grid o s).filter P => x.val)).det

@[simp] theorem grid_full (o : Point V) : grid o univ = univ := by simp [grid]

theorem zero_case (w : ∀ i, V i → ℝ) (p : Law V) (o : Point V) (P : Rel V)
    (h : ¬0 < density p o univ P) : mass w P = 0 := by
  unfold mass
  refine sum_eq_zero fun T _ => if_neg ?_
  rintro ⟨tree, allowed⟩
  apply h
  unfold density
  rw [grid_full]
  refine prod_pos fun i _ => prod_pos fun l hl => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hl
  obtain ⟨y,hy,he⟩ := tree.hits i x
  apply sum_pos'
  · intro z _
    split
    · exact (p.pos _ _).le
    · exact le_rfl
  · exact ⟨y, mem_univ _, by rw [if_pos ⟨he,allowed y hy⟩]; exact p.pos _ _⟩

theorem density_nonneg (p : Law V) (o : Point V) (s : Finset I) (P : Rel V) :
    0 ≤ density p o s P := by
  refine prod_nonneg fun i _ => prod_nonneg fun l _ => sum_nonneg fun x _ => ?_
  split
  · exact (p.pos _ _).le
  · exact le_rfl
end Ferrers
