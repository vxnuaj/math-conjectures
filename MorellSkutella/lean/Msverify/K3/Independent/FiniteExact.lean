import Msverify.K3.Independent.FiniteNetwork
import Msverify.K3.Independent.FiniteDecision
import Msverify.K3.Independent.FiniteRouting

namespace Msverify.K3.Game

open Finset Network Network.Vertex

variable {k n : ℕ} {d : Fin k → ℕ} {R : ℕ} {t : Fin n → Fin k}

theorem sufficient (hc : Copies t d) (win : Wins t d R) : Strict d R := by
  intro V A fv fa ev ea u v s targets x ac hi hn hx
  have hf := (C1.equationOne_iff hi hn).mp hx
  have h : FractionalMultiflow u v s targets (fun i => 1 * (d i : ℝ)) x := by
    simpa using hf
  obtain ⟨p,_,hp⟩ := route hc win ((C1.ranked_iff_acyclic _ _).mpr ac) hn
    (by norm_num : (0 : ℝ) < 1) h
  exact ⟨p,by simpa using hp⟩

theorem fixed (hc : Copies t d) (R : ℕ) : test t d R = true ↔ Strict d R := by
  rw [test_iff]
  exact ⟨sufficient hc,necessary hc⟩

theorem decision (d : Fin k → ℕ) (R : ℕ) : checkVector d R = true ↔ Strict d R := by
  rw [vector_iff]
  constructor
  · rintro ⟨t,hc,win⟩
    exact sufficient hc win
  intro h
  obtain ⟨t,hc⟩ := labeling d
  exact ⟨t,hc,necessary hc h⟩

/-- A failed test has a short witness on a specified graph. The edge loads are
natural numbers. Paths are unrestricted and destinations are distinct. -/
theorem counter (hc : Copies t d) (bad : checkVector d R = false) :
    ∃ L : List (Finset (Fin n)), L.length ≤ limit k n ∧
    C1.Acyclic (Network.tail L.get) (Network.head L.get t) ∧
    Function.Injective (Vertex.sink (Ω := Fin n) (n := L.length) (r := k)) ∧
    (∀ i : Fin k, (sink i : Vertex (Fin n) L.length k) ≠ source) ∧
    C1.EquationOne (Network.tail L.get) (Network.head L.get t) source sink
      (fun i => (d i : ℝ)) (mass L.get (fun _ => 1)) ∧
    (∀ a, ∃ j : ℕ, mass L.get (fun _ => 1) a = (j : ℝ)) ∧
    ∀ p : Routing (Network.tail L.get) (Network.head L.get t) source sink, ∃ a,
      (R : ℝ) ≤ |routingLoad (Network.tail L.get) (Network.head L.get t)
        (fun i => (d i : ℝ)) p a - mass L.get (fun _ => 1) a| := by
  have h : ¬ Wins t d R := fun win =>
    Bool.false_ne_true (bad.symm.trans ((decision d R).mpr (sufficient hc win)))
  rw [cutoff] at h
  push Not at h
  obtain ⟨L,hL,no⟩ := h
  refine ⟨L,hL,(C1.ranked_iff_acyclic _ _).mp (ranked L.get t),
    fun i j h => Vertex.sink.inj h,fun i => by simp,?_,?_,?_⟩
  · apply equation L.get t _ _ (fun _ => by norm_num)
    intro j
    rw [← hc j,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  · rintro (⟨_,_⟩|m)
    · exact ⟨1,by simp [mass]⟩
    exact ⟨(L.get m).card,by simp [mass]⟩
  intro p
  by_contra! hp
  obtain ⟨f,ht,hr⟩ := read_run L p hp
  exact no f ht hr

end Msverify.K3.Game
