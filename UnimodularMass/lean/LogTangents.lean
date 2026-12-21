import SignedLocal
noncomputable section
open Finset Real Matrix
namespace Mass.Law

theorem logLine (p : Law) {k : ℤ} (h : 0 < p.p k) (h' : 0 < p.p (k+1)) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧
    (∀ i : ℤ, 0 < p.p i → f i ≤ -log (p.p i)) ∧
    f k = -log (p.p k) ∧ f (↑(k+1 : ℤ)) = -log (p.p (k+1)) := by
  let f := fun x : ℝ => -log (p.p k) - (x-k) * (log (p.p (k+1))-log (p.p k))
  refine ⟨f,⟨convex_univ,?_⟩,?_,by simp [f],?_⟩
  · intro x _ y _ c d _ _ e
    simp only [smul_eq_mul,f]
    rw [show d = 1-c by linarith]
    exact le_of_eq (by ring)
  · intro i hi
    have a : 0 < p.p (min k i) := by rcases min_choice k i with e|e <;> rwa [e]
    have b : 0 < p.p (max (k+1) i) := by rcases max_choice (k+1) i with e|e <;> rwa [e]
    have s : Site p.p (min k i) (max (k+1) i) :=
      ⟨fun j u v => p.interval _ _ _ u v a b, fun j _ _ => p.lc j⟩
    unfold f
    linarith [s.secant (min_le_left k i) (show k < max (k+1) i by omega)
      (min_le_right k i) (le_max_right _ _)]
  · unfold f
    push_cast
    ring

theorem minorant (p : Law) (k : ℤ) (h : 0 < p.p k) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧
    (∀ i : ℤ, 0 < p.p i → f i ≤ -log (p.p i)) ∧ f k = -log (p.p k) := by
  by_cases a : 0 < p.p (k+1)
  · obtain ⟨f,c,b,e,_⟩ := p.logLine h a
    exact ⟨f,c,b,e⟩
  by_cases b : 0 < p.p (k-1)
  · obtain ⟨f,c,d,_,e⟩ := p.logLine b (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at e
    exact ⟨f,c,d,e⟩
  refine ⟨fun _ => -log (p.p k), convexOn_const _ convex_univ,?_,rfl⟩
  intro i hi
  rcases lt_trichotomy i k with lt|rfl|gt
  · exact (b (p.interval i (k-1) k (by omega) (by omega) hi h)).elim
  · exact le_rfl
  exact (a (p.interval k (k+1) i (by omega) (by omega) h hi)).elim

theorem finiteLog (p : Law) (S : Finset ℤ) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ i : ℤ, 0 < p.p i → f i ≤ -log (p.p i)) ∧
    (∀ i ∈ S, 0 < p.p i → f i = -log (p.p i)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,convexOn_const _ convex_univ,fun _ => le_rfl,?_,by simp⟩
    intro i hi
    exact neg_nonneg.mpr (log_nonpos hi.le
      (Discrete.Prob.le ⟨p.nonneg,p.prob⟩ i))
  | @insert k S _ ih =>
    obtain ⟨g,c,d,e,H⟩ := ih
    by_cases h : 0 < p.p k
    · obtain ⟨f,u,v,y⟩ := p.minorant k h
      refine ⟨g ⊔ f,c.sup u,fun x => (d x).trans (le_sup_left (a := g x) (b := f x)),
        fun i hi => sup_le (e i hi) (v i hi),?_⟩
      intro i hi hp
      refine le_antisymm (sup_le (e i hp) (v i hp)) ?_
      rcases mem_insert.mp hi with rfl|s
      · exact le_sup_of_le_right y.ge
      exact le_sup_of_le_left (H i s hp).ge
    refine ⟨g,c,d,e,fun i hi hp => ?_⟩
    rcases mem_insert.mp hi with rfl|s
    · exact (h hp).elim
    exact H i s hp

end Mass.Law
