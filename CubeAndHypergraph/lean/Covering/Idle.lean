import Covering.Shift

/-! Several letters can play the role of zero in the subspace label.
The label of a cell also records the sum of the vectors in each
letter class, modulo the active span. -/
open Finset
noncomputable section
namespace Cube.Idle
variable {I : Type} [DecidableEq I] [Fintype I] {q l : ℕ} [NeZero q]

def collapse (a : Fin q) : Fin q := if a.val < q/2 then 0 else a
def plain (P : Cell I q) : Cell I q := fun i => (P i).map collapse
def support (D : Finset I) (x : I → Fin q) := base D (collapse ∘ x) ∪ D
def fiber (P : Cell I q) (a : Option (Fin q)) := univ.filter fun i => P i = a

variable {P Q A : Cell I q} {D : Finset I} {x : I → Fin q}
omit [DecidableEq I] [NeZero q] in
@[simp] lemma mem_fiber {i : I} {a : Option (Fin q)} : i ∈ fiber P a ↔ P i = a := by
  simp [fiber]

omit [DecidableEq I] in
@[simp] lemma stars_plain (P : Cell I q) : stars (plain P) = stars P := by
  ext i; simp [plain]

lemma row_plain (hp : P ∈ row D x l) : plain P ∈ row D (collapse ∘ x) l := by
  obtain ⟨hc,he⟩ := mem_row.mp hp
  exact mem_row.mpr ⟨by rwa [stars_plain],fun i hi => by simp [plain,he i hi]⟩

lemma live_subset (hp : P ∈ row D x l) : live (plain P) ⊆ support D x := by
  intro i hi
  by_cases hd : i ∈ D
  · exact mem_union_right _ hd
  have h := active.mp hi
  simp [plain,(mem_row.mp hp).2 i hd] at h
  exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hd,h⟩)

omit [DecidableEq I] in
lemma same_active (he : plain P = plain Q) {i : I} (hi : i ∈ live (plain P)) :
    P i = Q i := by
  have h := congrFun he i
  have ha := active.mp hi
  simp only [plain] at h ha
  cases h1 : P i <;> cases h2 : Q i <;> simp [h1,h2,collapse] at h ha ⊢
  split at h <;> split at h <;> grind

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V]
abbrev Mark (V : Type) (q : ℕ) := Label V q × (Option (Fin q) → Finset V)
def mark (v : I → V) (P : Cell I q) : Mark V q :=
  (label v (plain P),fun a => cos (sums v (live (plain P))) (∑ i ∈ fiber P a, v i))

variable {v : I → V}

omit [Fintype I] in
lemma cos_iff {B : Finset I} {a b : V} :
    cos (sums v B) a = cos (sums v B) b ↔ a + b ∈ sums v B := by
  rw [cos_fiber]
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    rwa [add_assoc,twice,add_zero]
  intro h
  exact mem_image.mpr ⟨_,h,by rw [add_assoc,twice,add_zero]⟩

lemma recover (hi : Indep v (support D x)) :
    Set.InjOn (mark (q:=q) v) ↑(row D x l) := by
  intro P hp Q hq he
  have hs := live_subset hp
  have hc : Clean v D (plain P) :=
    ⟨hi.mono hs,fun i hi' => hi.outside (mem_union_right _ hi') hs⟩
  have he' : plain P = plain Q :=
    (hc.unique (row_plain hp) (row_plain hq) (congrArg Prod.fst he.symm)).symm
  have hdiff (a : Option (Fin q)) : fiber P a = fiber Q a := by
    let U := symmDiff (fiber P a) (fiber Q a)
    have h (i : I) (hu : i ∈ U) : P i ≠ Q i := by
      intro eq
      simp [U,symmDiff_def,eq] at hu
    have hU : U ⊆ support D x := by
      intro i hu
      apply mem_union_right
      by_contra hn
      exact h i hu (((mem_row.mp hp).2 i hn).trans ((mem_row.mp hq).2 i hn).symm)
    have e := congrFun (congrArg Prod.snd he) a
    change cos (sums v (live (plain P))) (∑ i ∈ fiber P a,v i) =
      cos (sums v (live (plain Q))) (∑ i ∈ fiber Q a,v i) at e
    rw [← he',cos_iff,← sum_diff] at e
    obtain ⟨S,hS,hv⟩ := mem_sums.mp e
    have hsu : S = U := hi.unique (hS.trans hs) hU hv
    have hzero : U = ∅ := eq_empty_of_forall_notMem fun i hu =>
      h i hu (same_active he' (hS (hsu.symm ▸ hu)))
    exact symmDiff_eq_bot.mp hzero
  funext i
  have e : i ∈ fiber Q (P i) := (hdiff _).symm ▸ (mem_fiber.mpr rfl)
  exact (mem_fiber.mp e).symm

end Cube.Idle
