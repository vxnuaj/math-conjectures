import Msverify.K3.Independent.FinitePattern
import Msverify.K3.Independent.FiniteRadius

namespace Msverify.K3.Game

open C1 Finset Signs

def StrictAt (k : ℕ) [NeZero k] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
    Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → EquationOne u v s t d x →
    ∃ p : Routing u v s t, ∀ a, |routingLoad u v d p a - x a| < largest d

variable {k : ℕ} [NeZero k] {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {u v : A → V} {s : V} {t : Fin k → V}
    {d : Fin k → ℝ} {x : A → ℝ}

omit [Fintype V] [Fintype A] [DecidableEq V] [NeZero k] in
theorem discrete {e : Fin k → ℕ} {g : A → ℕ} {p : Routing u v s t} {a : A} {N : ℕ}
    (h : |routingLoad u v (lift e) p a - lift g a| < ((N+1 : ℕ) : ℝ)) :
    |routingLoad u v (lift e) p a - lift g a| ≤ (N : ℝ) := by
  let z : ℤ := (∑ i, (e i : ℤ) * (p i).flow a) - (g a : ℤ)
  have eq : routingLoad u v (lift e) p a - lift g a = (z : ℝ) := by
    simp [z,lift,routingLoad]
  rw [eq] at h ⊢
  have hi : |z| < ((N+1 : ℕ) : ℤ) := by exact_mod_cast h
  exact_mod_cast (show |z| ≤ (N : ℤ) by omega)

/-- The threshold offset is zero for strict rounding and one for weak rounding. -/
theorem supported_of_tests {strict : Bool}
    (tests : ∀ N : ℕ, 0 < N → N ≤ bound (k + Fintype.card A) →
      passes k N (if strict then N else N+1) = true)
    (ac : Acyclic u v) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow u v s t d x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧ ∀ a,
      if strict then |routingLoad u v d p a - x a| < largest d
      else |routingLoad u v d p a - x a| ≤ largest d := by
  obtain ⟨e,g,he,hg,hf,heq⟩ := pattern hd hx
  let N := univ.sup e
  have hN : 0 < N := (he 0).1.trans_le (le_sup (f := e) (mem_univ _))
  have hu : N ≤ bound (k + Fintype.card A) := Finset.sup_le fun i _ => (he i).2
  have hs := (passes_iff ..).mp (tests N hN hu) e (fun i => (he i).1) rfl
  obtain ⟨l,hc⟩ := labeling e
  have hy : FractionalMultiflow u v s t (fun i => 1 * (e i : ℝ)) (lift g) := by
    simp only [one_mul]
    exact hf
  obtain ⟨p,hp,hr⟩ := route hc (necessary hc hs) ((ranked_iff_acyclic ..).mpr ac) hn
    (by norm_num : (0 : ℝ) < 1) hy
  simp only [one_mul] at hr
  have hmax : largest (lift e) = (N : ℝ) := scale_max e
  refine ⟨p,fun i a ha => (hg a).2.mp ?_,fun a => ?_⟩
  · simpa [lift] using hp i a ha
  cases strict
  · apply (heq p a).2.mpr
    rw [hmax]
    exact discrete (hr a)
  apply (heq p a).1.mpr
  rw [hmax]
  exact hr a

theorem strict_grids (k : ℕ) [NeZero k] :
    StrictAt k ↔ ∀ N : ℕ, 0 < N → passes k N N = true := by
  constructor
  · intro h N _
    apply (passes_iff ..).mpr
    intro e he hm V A fv fa ev ea u v s t x ac hi hn hx
    obtain ⟨p,hp⟩ := h V A u v s t _ x ac hi hn (fun i => by exact_mod_cast he i) hx
    rw [scale_max,hm] at hp
    exact ⟨p,hp⟩
  intro tests V A fv fa ev ea u v s t d x ac hi hn hd hx
  obtain ⟨p,_,hp⟩ := supported_of_tests (strict := true) (fun n h _ => tests n h)
    ac hn hd ((equationOne_iff hi hn).mp hx)
  exact ⟨p,hp⟩

theorem weak_supported (h : At k) (ac : Acyclic u v) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow u v s t d x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧ ∀ a,
      |routingLoad u v d p a - x a| ≤ largest d :=
  supported_of_tests (strict := false) (fun n hp _ => (all_grids k).mp h n hp) ac hn hd hx

theorem strict_supported (h : StrictAt k) (ac : Acyclic u v) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow u v s t d x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧ ∀ a,
      |routingLoad u v d p a - x a| < largest d :=
  supported_of_tests (strict := true) (fun n hp _ => (strict_grids k).mp h n hp) ac hn hd hx

end Msverify.K3.Game
