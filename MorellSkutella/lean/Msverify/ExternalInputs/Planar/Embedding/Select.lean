/- Ordered rounding for the resulting family, retaining every arc identity. -/
import Msverify.ExternalInputs.Planar.Embedding.Routes
import Msverify.ExternalInputs.Planar.Color.Interval
import Msverify.ExternalInputs.Planar.Rounding.Graph
namespace Msverify.Planar
open Finset Color Relation EstablishedBounds.Splice Wiring
variable {S V A : Type*} {s : V} {l : S → V} {o : S → ℕ} {m : S → S}
  {u v : A → V} {W : Wiring l o m s}
namespace Copies
variable (C : Copies W u v)
variable {a b : S} {e : A} {j : Roots l s}

theorem good [Fintype S] [DecidableEq S] [DecidableEq V] [DecidableEq A]
    {k : ℕ} [NeZero k] {t : Fin k → V} (ht : Function.Injective t) (d : Fin k → ℝ)
    (f : A → ℝ) (hd : ∀ i, 0 < d i)
    (stop : ∀ z, m z = z → ∃ i, t i = l z)
    (hdem : ∀ i, ((univ.filter fun z => l z = t i ∧ m z = z).card : ℝ) = d i)
    (harc : ∀ e, ((univ.filter fun z => C.arc z = some e).card : ℝ) = f e)
    (hp : Plane l o m) : C1.Good u v s t d f := by
  letI := W.rootOrder
  have mono : StrictMono fun j : Roots l s => o j.val := fun _ _ h => h
  obtain ⟨L,hL⟩ := label (W := W) stop
  obtain ⟨p,hr⟩ := C.routes L hL
  have eq (j i) : W.dest j = t i ↔ L j = i :=
    (congrArg (· = t i) (hL j).symm).to_iff.trans ht.eq_iff
  have users (e) (j) : j ∈ (univ.filter fun j => e ∈ (p j).arcs) ↔ C.Occurs e j := by
    simp only [mem_filter,mem_univ,true_and]
    exact hr _ _
  apply good_of_ordered L (fun _ => 1) p hd (fun _ => zero_le_one)
  · intro i
    simpa only [sum_const, nsmul_eq_mul, mul_one,← labels ht hL] using hdem i
  · intro e
    simpa only [sum_const, nsmul_eq_mul, mul_one,← C.counts _ _ (users e)] using harc e
  · intro a b c d hab hbc hcd hac hbd
    apply (eq _ _).mp
    rw [hL]
    apply (W.bundle mono).nonInterleaving hp hab hbc hcd
    · rw [← hL,← hL,hac]
    rw [← hL,← hL,hbd]
  · intro e
    obtain ⟨T,hc,hu⟩ := (W.bundle mono).circular hp (C.group mono e _ (users e))
    refine ⟨T,hc,fun i => ?_⟩
    simpa only [eq] using hu (t i)

end Copies
end Msverify.Planar

