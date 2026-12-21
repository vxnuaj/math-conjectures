import StableForms
noncomputable section
open Finset Polynomial
open scoped Polynomial ComplexConjugate
namespace Mass.Stable

theorem rootProduct (P : ℂ[X]) :
    ∃ r : Fin P.natDegree → ℂ, (∀ i, r i ∈ P.roots) ∧
      ∀ x : ℂ, P.eval x = P.leadingCoeff * ∏ i, (x-r i) := by
  have e : P.natDegree = P.roots.toList.length := by
    rw [Multiset.length_toList,(IsAlgClosed.splits P).natDegree_eq_card_roots]
  rw [e]
  refine ⟨P.roots.toList.get,fun i => Multiset.mem_toList.mp (List.get_mem _ i),fun x => ?_⟩
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots]
  congr 1
  have eq (l : List ℂ) : (l.map (fun a => x-a)).prod = ∏ i, (x-l.get i) := by
    conv => lhs; rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [← eq]
  conv => lhs; rw [← Multiset.coe_toList P.roots]
  rfl

theorem factorReal {P : ℝ[X]} {Q : ℂ[X]} (hp : ∀ x, 0 < x → 0 < P.eval x)
    (hq : ∀ x : ℝ, Q.eval (x:ℂ) = Complex.ofReal (P.eval x))
    (hc : ∀ x : ℂ, Q.eval (conj x) = conj (Q.eval x))
    (nr : ∀ x : ℂ, 0 < x.im → Q.eval x ≠ 0) :
    ∃ (u : Fin Q.natDegree → ℝ) (c : ℝ), (∀ i, 0 ≤ u i) ∧
      ∀ x, P.eval x = c*∏ i, (x+u i) := by
  obtain ⟨r,hr,e⟩ := rootProduct Q
  have nz : Q ≠ 0 := by
    intro h
    have a := hq 1
    rw [h,eval_zero] at a
    exact (hp 1 one_pos).ne (Complex.ofReal_eq_zero.mp a.symm).symm
  have rt (i) : Q.eval (r i) = 0 := (mem_roots nz).mp (hr i)
  have im (i) : (r i).im = 0 := by
    rcases lt_trichotomy (r i).im 0 with h|h|h
    · exact False.elim (nr (conj (r i)) (by rw [Complex.conj_im]; exact neg_pos.mpr h)
        (by rw [hc,rt,map_zero]))
    · exact h
    · exact False.elim (nr (r i) h (rt i))
  have rx (i) : ((r i).re : ℂ) = r i := by simpa [im i] using Complex.re_add_im (r i)
  refine ⟨fun i => -(r i).re,Q.leadingCoeff.re,fun i => ?_,fun x => ?_⟩
  · apply neg_nonneg.mpr
    by_contra! h
    have a := hq (r i).re
    rw [rx,rt] at a
    exact (hp _ h).ne' (Complex.ofReal_eq_zero.mp a.symm)
  · have f := congrArg Complex.re ((hq x).symm.trans (e (x:ℂ)))
    have pr : (∏ i, ((x:ℂ)-r i)) = ((∏ i, (x+ -(r i).re) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_prod,Complex.ofReal_add,Complex.ofReal_neg,rx,sub_eq_add_neg]
    rw [pr,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at f
    exact f
end Mass.Stable
