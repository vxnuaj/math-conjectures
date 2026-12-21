import PairFibers
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Pairs
open Counting Rays Discrete
variable {r B : ℕ}

theorem geoFit {t : ℝ} (h : 0 ≤ t) :
    ∃ P : Law, P.p = rayMass 0 1 t ∧
    Fit (Set.Ici 0) t P (log (t/(1+t))) (g t) ∧ P.variance = t*(1+t) := by
  obtain ⟨p,e,m,v,_⟩ := rayLaw 0 (d := 1) (Or.inl rfl) h
  refine ⟨p,e,⟨by simpa using m,?_,?_,?_⟩,v⟩
  · intro x hx
    rw [e] at hx
    have w := ((raySupport (a := 0) (d := 1) (Or.inl rfl) h x).mp
      ((rayNN _ _ h _).lt_of_ne hx.symm)).1
    simpa using w
  · intro x hx
    rw [e] at hx ⊢
    simpa using rayLog (a := 0) (d := 1) (Or.inl rfl) h x hx
  intro x hx z
  rw [e] at z
  have eq : ¬ (t = 0 → x = 0) := fun k =>
    ((raySupport (a := 0) (d := 1) (Or.inl rfl) h x).mpr ⟨by simpa using hx,k⟩).ne' z
  push Not at eq
  obtain ⟨rfl,w⟩ := eq
  left
  simp at hx ⊢
  exact hx.lt_of_ne w.symm

theorem valueSum {z : Param (r+r)} (hz : z ∈ realFiber (matrix r) (dom r) (target r B)) :
    value (dom r) z = ∑ i, g (z (f i)) + ∑ i, g (z (s i)) := by
  have nonneg (i) : 0 ≤ z i := by
    obtain ⟨l,hl,_,_,le,_⟩ := hz.1 i
    exact le_trans (by exact_mod_cast (show 0 ≤ l from hl)) le
  choose p _ hp _ using fun i => geoFit (nonneg i)
  have a : compatible (dom r) z p (fun i => log (z i/(1+z i))) (fun i => g (z i)) := hp
  rw [maximumValue (givesLaw a) (maxAt a),givesEntropy a,
    ← Equiv.sum_comp (finSumFinEquiv (m := r) (n := r)),Fintype.sum_sum_type]
  rfl

def swap (x : Param (r+r)) : Param (r+r) :=
  fun i => Sum.elim (x ∘ s) (x ∘ f) (finSumFinEquiv.symm i)

theorem swapF (x : Param (r+r)) (i : Fin r) : swap x (f i) = x (s i) := by
  unfold swap f
  rw [Equiv.symm_apply_apply]
  rfl

theorem swapS (x : Param (r+r)) (i : Fin r) : swap x (s i) = x (f i) := by
  unfold swap s
  rw [Equiv.symm_apply_apply]
  rfl

theorem optimum (r B : ℕ) :
    let z := fun _ : Fin (r+r) => (B:ℝ)/2
    z ∈ realFiber (matrix r) (dom r) (target r B) ∧
    IsMaxOn (value (dom r)) (realFiber (matrix r) (dom r) (target r B)) z ∧
    value (dom r) z = 2*r*g (B/2) := by
  have ne : (points (matrix r) (dom r) (target r B)).Nonempty := by
    apply (Set.ncard_pos (exactCount r B).1).mp
    rw [(exactCount r B).2]
    positivity
  obtain ⟨z,⟨hz,h⟩,uniq⟩ := uniqueMean (tu r) (fun _ => Or.inr (Or.inl ⟨0,rfl⟩))
    (exactCount r B).1 ne
  have hx (i : Fin r) : z (f i) + z (s i) = B := by
    rw [← realActs,show liftA (matrix r) *ᵥ z = liftV (target r B) from hz.2]
    simp [liftV,target]
  have m : swap z ∈ realFiber (matrix r) (dom r) (target r B) := by
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective i
      rcases j with j|j
      · have t := hz.1 (s j)
        rwa [← swapF z j] at t
      have t := hz.1 (f j)
      rwa [← swapS z j] at t
    funext j
    rw [realActs,swapF,swapS,add_comm,hx]
    simp [liftV,target]
  have v : value (dom r) (swap z) = value (dom r) z := by
    simp only [valueSum m,valueSum hz,swapF,swapS,add_comm]
  have e : swap z = z := uniq _ ⟨m,fun _ h' => le_trans (h h') v.ge⟩
  have eq (i : Fin r) : z (f i) = z (s i) := by rw [← swapF z i,e]
  have all : z = fun _ => (B:ℝ)/2 := by
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective i
    rcases j with j|j
    · change z (f j) = _
      linarith [hx j,eq j]
    change z (s j) = _
    linarith [hx j,eq j]
  subst z
  refine ⟨hz,h,?_⟩
  rw [valueSum hz]
  simp
  ring

end Mass.Examples.Pairs
