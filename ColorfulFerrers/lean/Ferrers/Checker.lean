import Ferrers.Mixed
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers

theorem prod_with_loss {X : Type} (s : Finset X) (f g : X → ℝ)
    (nn : ∀ i ∈ s, 0 ≤ f i) (le : ∀ i ∈ s, f i ≤ g i)
    (r : ℝ) {x : X} (hx : x ∈ s) (he : f x ≤ r * g x) :
    (∏ i ∈ s, f i) ≤ r * (∏ i ∈ s, g i) := by
  classical
  rw [← mul_prod_erase _ f hx,← mul_prod_erase _ g hx,← mul_assoc]
  exact mul_le_mul he (prod_le_prod (fun i hi => nn i (mem_of_mem_erase hi))
    (fun i hi => le i (mem_of_mem_erase hi)))
    (prod_nonneg fun i hi => nn i (mem_of_mem_erase hi)) ((nn x hx).trans he)

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i j : I}

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem unmixed (sq : Squares s P) (hi : i ∈ s) (hj : j ∈ s.erase i) (a b : V i)
    (x : Point V) : ¬Mixed (atLabel i a P) (atLabel i b P) j x := by
  rintro ⟨c,d,h1,h2,h3,h4⟩
  have ne := (mem_erase.mp hj).1
  have h := sq i j hi (mem_of_mem_erase hj) ne.symm a b c d x
  simp only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne.symm] at h
  unfold atLabel at *
  exact (h ⟨Or.inl h1,Or.inr h3⟩).elim (fun e => h2 e.2) (fun e => h4 e.1)

theorem mixed_witness (sup : Supported s P) (sq : ¬Squares s P) :
    ∃ i j, i ∈ s ∧ j ∈ s.erase i ∧ ∃ a b : V i, a ≠ b ∧
    ∃ x ∈ grid o ((s.erase i).erase j), Mixed (atLabel i a P) (atLabel i b P) j x := by
  unfold Squares at sq
  push Not at sq
  obtain ⟨i,j,hi,hj,ne,a,b,c,d,h⟩ := sq
  rw [Pi.le_def] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  let y : Point V := fun k => if k ∈ (s.erase i).erase j then x k else o k
  have hy : y ∈ grid o ((s.erase i).erase j) := by
    rw [on_grid]
    intro k hk
    exact if_neg hk
  have e (u : V i) (v : V j) : P (update (update x j v) i u) ↔
      P (update (update y j v) i u) := by
    apply sup
    intro k hk
    by_cases ki : k = i
    · subst k; simp
    by_cases kj : k = j
    · subst k; simp [ki]
    simp [ki,kj,hk,y]
  replace h := h.not_ge
  simp only [step,Bool.false_eq_true,↓reduceIte,update_comm ne,e,le_Prop_eq] at h
  have ab : a ≠ b := by intro he;subst b;tauto
  refine ⟨i,j,hi,mem_erase.mpr ⟨ne.symm,hj⟩,a,b,ab,y,hy,?_⟩
  unfold Mixed atLabel
  by_cases l : P (update (update y j c) i a)
  · exact ⟨c,d,by tauto⟩
  · exact ⟨d,c,by tauto⟩

theorem box_same (sq : Squares s P) (hi : i ∈ s) (a b : V i) :
    Hbox w o (s.erase i) (step false i a b P) * Hbox w o (s.erase i) (step true i a b P) =
    Hbox w o (s.erase i) (atLabel i a P) * Hbox w o (s.erase i) (atLabel i b P) := by
  simp only [Hbox,← prod_mul_distrib]
  refine prod_congr rfl fun j hj => prod_congr rfl fun x _ => ?_
  exact line_same w _ _ j x (unmixed sq hi hj a b x)

theorem box_loss (A B : Rel V) (hj : j ∈ s) {x : Point V} (hx : x ∈ grid o (s.erase j))
    (g : ℝ) (hg : 0 ≤ g) (bad : Opposite w A B j x g) :
    Hbox w o s (fun y => A y ∨ B y) * Hbox w o s (fun y => A y ∧ B y) ≤
    (1-g) * (Hbox w o s A * Hbox w o s B) := by
  have le (k : I) (y : Point V) :
      lineMass w (fun z => A z ∨ B z) k y * lineMass w (fun z => A z ∧ B z) k y ≤
      lineMass w A k y * lineMass w B k y := by
    rw [line_saving]
    exact sub_le_self _ (mul_nonneg (diff_nn w A B k y) (diff_nn w B A k y))
  simp only [Hbox,← prod_mul_distrib]
  refine prod_with_loss _ _ _ (fun _ _ => prod_nonneg fun _ _ =>
    mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _)) (fun k _ => prod_le_prod
      (fun _ _ => mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _)) (fun y _ => le k y)) _ hj ?_
  exact prod_with_loss _ _ _ (fun _ _ => mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _))
    (fun y _ => le j y) _ hx (line_loss w A B j x g hg bad)
end Ferrers
