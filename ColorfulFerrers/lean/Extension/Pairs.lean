import Extension.Facets
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (r : ∀ i, V i → ℕ)
variable {J : Type} [Fintype J] [DecidableEq J] (o : Point V)
    (B S : Rel V) (g : Fin 2 × J → Point V)

def odds (i : I) (a b : V i) :=
  (w.p i a * w.p i b) / ((residual w r i a - w.p i a) * (residual w r i b - w.p i b))

omit [Fintype I] [DecidableEq I] in
theorem pivot_prod (i : I) (a b : V i) (he : r i a = r i b) (ne : a ≠ b)
    (ha : pivot w r i a a ≠ 0) (hb : pivot w r i b b ≠ 0) :
    pivot w r i a b * pivot w r i b a =
      pivot w r i a a * pivot w r i b b * odds w r i a b := by
  have pa := (tail_pos w r i a).ne'
  have pb := (tail_pos w r i b).ne'
  simp only [pivot,he,ne,Ne.symm ne,lt_self_iff_false, ↓reduceIte,
    Real.mul_self_sqrt (w.pos _ _).le,odds] at ha hb ⊢
  have ha' : residual w r i a - w.p i a ≠ 0 := sub_ne_zero.mpr fun e => ha
    (by rw [← e,div_self pa,sub_self])
  have hb' : residual w r i b - w.p i b ≠ 0 := sub_ne_zero.mpr fun e => hb
    (by rw [← e,div_self pb,sub_self])
  field_simp
  have h : Real.sqrt (w.p i a)^2 = w.p i a := Real.sq_sqrt (w.pos _ _).le
  have k : Real.sqrt (w.p i b)^2 = w.p i b := Real.sq_sqrt (w.pos _ _).le
  ring_nf
  simp only [h,k]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Fintype J] [DecidableEq J] in
theorem injection [Nonempty I] (code : Law.Code g) : Injective g := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact code i (congrArg (Law.line i) h)

theorem pairs [Nonempty I] (code : Law.Code g) (f : ∀ a, edge r B (g a))
    (hs : ∀ z, S z ↔ B z ∨ ∃ a, g a = z) (base : Ample univ B)
    (sep : ∀ j k : J, j ≠ k → ∀ a b : Fin 2, ∃ i,
      r i (g (b,k) i) < r i (g (a,j) i))
    (same : ∀ j i, r i (g (0,j) i) = r i (g (1,j) i))
    (dif : ∀ j i, g (0,j) i ≠ g (1,j) i)
    (pos : 0 < Hbox w o univ S) :
    minor w o univ S / Hbox w o univ S =
      ∏ j, (1 - ∏ i, odds w r i (g (0,j) i) (g (1,j) i)) := by
  have hB := (kernel_classification w o B).2.mpr (.inr base)
  have hd := front_det w r o B S g (injection g code) f hs
  have hh := front_lines w r o B S g code f hs
  let M := fun j => Matrix.of fun a b => entry w r (g (a,j)) (g (b,j))
  have d : (Matrix.of fun a b => entry w r (g a) (g b)) = blockDiagonal M := by
    ext ⟨a,j⟩ ⟨b,k⟩
    rw [blockDiagonal_apply,of_apply]
    by_cases e : j = k
    · subst k; rw [if_pos rfl];rfl
    exact (kill w r _ _ (sep j k e a b)).trans (if_neg e).symm
  rw [d,det_blockDiagonal,hB] at hd
  have nn (u : Fin 2 × J) : entry w r (g u) (g u) ≠ 0 := by
    intro e
    apply pos.ne'
    rw [hh,prod_eq_zero (mem_univ u) e,mul_zero]
  have n (u : Fin 2 × J) (i : I) : pivot w r i (g u i) (g u i) ≠ 0 :=
    fun e => nn u (prod_eq_zero (mem_univ i) e)
  have m (j : J) : (M j).det =
      (∏ a : Fin 2, entry w r (g (a,j)) (g (a,j))) *
        (1 - ∏ i, odds w r i (g (0,j) i) (g (1,j) i)) := by
    have p := prod_congr (s₁ := (univ : Finset I)) rfl (fun i _ =>
      pivot_prod w r i _ _ (same j i) (dif j i) (n (0,j) i) (n (1,j) i))
    simp only [prod_mul_distrib] at p
    rw [det_fin_two,Fin.prod_univ_two]
    simp only [M,of_apply,entry,mul_sub,mul_one,p]
  rw [div_eq_iff pos.ne',hd,hh,Fintype.prod_prod_type_right]
  simp_rw [m]
  rw [prod_mul_distrib]
  ring
end Ferrers.Stab
