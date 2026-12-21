import Extension.Eliminate
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (r : ∀ i, V i → ℕ)

def residual (j : I) (a : V j) :=
  1 - ∑ x, if r j x < r j a then w.p j x else 0

def row (j : I) (a b : V j) : ℝ :=
  (if a = b then 1 else 0) + (if r j b < r j a then Real.sqrt (w.p j a) /
    residual w r j a * Real.sqrt (w.p j b) else 0)

def pivot (j : I) (a b : V j) : ℝ :=
  if r j b < r j a then 0 else (if a = b then 1 else 0) -
    Real.sqrt (w.p j a) * Real.sqrt (w.p j b) / residual w r j a

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem tail_pos (j : I) (a : V j) : 0 < residual w r j a := by
  apply sub_pos.mpr
  refine lt_of_lt_of_le (sum_lt_sum ?_ ?_) (w.total j)
  · intro b _
    split <;> [exact le_rfl;exact (w.pos _ _).le]
  exact ⟨a,mem_univ _,by simpa using w.pos j a⟩

omit [Fintype I] [DecidableEq I] in
theorem row_mul (j : I) (a z : V j) :
    ∑ b, row w r j a b * w.entry j b z = pivot w r j a z := by
  have sm : ∑ b, row w r j a b * Real.sqrt (w.p j b) = Real.sqrt (w.p j a) / residual w r j a := by
    let c := Real.sqrt (w.p j a) / residual w r j a
    have eq (b) : row w r j a b * Real.sqrt (w.p j b) =
        (if a = b then Real.sqrt (w.p j b) else 0) +
        c * (if r j b < r j a then w.p j b else 0) := by
      simp only [row,add_mul,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,mul_assoc,
        Real.mul_self_sqrt (w.pos _ _).le,c]
    simp_rw [eq]
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),← mul_sum]
    change _ + c * _ = c
    have h : c * residual w r j a = Real.sqrt (w.p j a) :=
      div_mul_cancel₀ _ (tail_pos w r j a).ne'
    unfold residual at h
    linarith only [h]
  simp only [Law.entry,mul_sub,←mul_assoc, sum_sub_distrib,← sum_mul,sm,mul_ite,
    mul_one,mul_zero,sum_ite_eq',if_pos (mem_univ _)]
  unfold row pivot
  by_cases lt : r j z < r j a
  · have ne : a ≠ z := fun e => by subst z;exact lt_irrefl _ lt
    simp [lt,ne]
  simp [lt]
  ring

def edge (B : Rel V) (x : Point V) : Prop :=
  (∀ z, B z → ∃ i, r i (z i) < r i (x i)) ∧
  (∀ z : Point V, (∀ i, r i (z i) ≤ r i (x i)) → (∃ i, r i (z i) < r i (x i)) → B z)

def co (x z : Point V) := ∏ i, row w r i (x i) (z i)
def entry (x z : Point V) := ∏ i, pivot w r i (x i) (z i)

omit [DecidableEq I] in
theorem kill (x z : Point V) (h : ∃ i, r i (z i) < r i (x i)) :
    entry w r x z = 0 := by
  obtain ⟨i,h⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [pivot,h])

variable {J : Type} [Fintype J] [DecidableEq J] (o : Point V)
theorem front_det (B S : Rel V) (g : J → Point V) (inj : Injective g)
    (f : ∀ a, edge r B (g a)) (hs : ∀ z, S z ↔ B z ∨ ∃ a, g a = z) :
    minor w o univ S = minor w o univ B * (Matrix.of fun a b => entry w r (g a) (g b)).det := by
  have out (a : J) : ¬B (g a) := by
    intro ha
    obtain ⟨i,l⟩ := (f a).1 _ ha
    exact lt_irrefl _ l
  unfold minor
  rw [grid_full]
  apply extend_det (w.gram univ id) (univ.filter B) (univ.filter S) g inj
    (by simpa using out) (by simpa using hs) (fun a => co w r (g a)) (fun a => entry w r (g a))
  · intro a z ne
    have nz (i) : row w r i (g a i) (z i) ≠ 0 :=
      fun h => ne (prod_eq_zero (mem_univ i) h)
    have ok (i) : z i = g a i ∨ r i (z i) < r i (g a i) := by
      by_contra! e
      exact nz i (by simp [row,e.1.symm,not_lt.mpr e.2])
    by_cases e : z = g a
    · exact Or.inr e
    left
    refine mem_filter.mpr ⟨mem_univ _,(f a).2 z (fun i => ?_) ?_⟩
    · rcases ok i with l|l
      · rw [l]
      exact l.le
    exact not_forall.mp (fun h => e (funext fun i => (ok i).resolve_right (h i))) |>.imp
      (fun i => not_not.mp)
  · intro a; simp [co,row]
  · intro a z
    simp only [co,Law.gram,entry,of_apply,id_eq,←prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => row w r i (g a i) b * w.entry i b (z i))]
    exact prod_congr rfl fun i _ => row_mul _ _ _ _ _
  exact fun a x hx => kill w r _ _ ((f a).1 x (mem_filter.mp hx).2)

end Ferrers.Stab
