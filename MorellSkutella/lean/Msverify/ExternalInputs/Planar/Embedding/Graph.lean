/- Combine integer expansion, local pairing, planar separation, interval
selection and passage to real flows on the original graph. -/
import Msverify.ExternalInputs.Planar.Embedding.Counts
import Msverify.ExternalInputs.Planar.Embedding.Select
import Msverify.ExternalInputs.Planar.Lift.Plane
import Msverify.ExternalInputs.Planar.Density.Graph
namespace Msverify.Planar
open Finset Color
variable {V A I : Type*} {u v : A → V} {t : I → V} {s : V}
  {d : I → ℤ} {f : A → ℤ} {o : A ⊕ A → ℕ}

open Lane
variable [Fintype A] [DecidableEq V] [DecidableEq A] {k : ℕ} [NeZero k]
  {t : Fin k → V} {d : Fin k → ℤ}

theorem Rotation.integer (R : Rotation u v o) (hg : IsRankedDAG u v)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (h : IntegralMultiflow u v s t d f) :
    C1.Good u v s t (fun i => (d i : ℝ)) (fun a => (f a : ℝ)) := by
  obtain ⟨r,hr⟩ := hg
  obtain ⟨W,hw,hw'⟩ := (layout R hr ht h (fun i => (hd i).le)).wire
  have C : ∃ C : Copies W u v, C.arc = arc := by
    refine ⟨⟨arc,by rw [hw]; exact hr,?_,?_,arc_block R t⟩,rfl⟩
    · rw [hw']
      rintro (a|a|b) e he <;> simp [arc] at he
      subst e
      exact ⟨id,by simp [mate],rfl,rfl⟩
    rw [hw']
    rintro (a|a|b) hn hm
    · exact ⟨a.1,rfl⟩
    · exact (hn trivial).elim
    exact (hm rfl).elim
  obtain ⟨C,hC⟩ := C
  apply C.good hi _ _ (fun i => by exact_mod_cast hd i) _
    (demands u v hi f (fun i => (hd i).le)) _ ((lift R t f d).plane R.plane)
  · rintro (a|a|b) hm <;> simp [mate] at hm
    exact ⟨b.1,rfl⟩
  · rw [hC]
    exact counts h.1 d

theorem Rotation.good [Fintype V] {d : Fin k → ℝ} {x : A → ℝ}
    (R : Rotation u v o) (ha : C1.Acyclic u v)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x) :
    C1.Good u v s t d x :=
  good_of_integer ha hi ht hd hx fun _ _ hb hz =>
    R.integer ((C1.ranked_iff_acyclic _ _).mpr ha) hi ht hb hz

theorem Rotation.excluded [Fintype V] {d : Fin k → ℝ} {x : A → ℝ}
    (ha : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d x)
    (hf : C1.Fails u v s t d x) : ¬ ∃ o, Rotation u v o :=
  fun ⟨_,R⟩ => C1.fails_iff.mp hf (R.good ha hi ht hd hx)

end Msverify.Planar

