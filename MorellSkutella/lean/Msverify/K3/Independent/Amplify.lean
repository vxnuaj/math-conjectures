/- A downward extension in the input mass at the third destination.
The routed weights and the error radius do not change. -/
import Msverify.K3.Independent.AmplifyPaths

namespace Msverify.K3.Amplify
open Vertex Filter Topology

/-- Two independent switches for strict inequalities and positive support. -/
def Fits (tight support : Bool) (D x y : ℝ) : Prop :=
  |y-x| ≤ D ∧ (tight = true → |y-x| < D) ∧ (support = true → x = 0 → y = 0)

/-- The input delivers D,D,c. The routing uses D,D,b. -/
def Claim (tight support : Bool) (D b c : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ),
    IsRankedDAG u v → Function.Injective t → (∀ i, t i ≠ s) →
    FractionalMultiflow u v s t (weights D c) x →
    ∃ R : Routing u v s t, ∀ a, Fits tight support D (x a) (routingLoad u v (weights D b) R a)

variable {D b c r : ℝ} {tight support : Bool}

noncomputable def load (D b : ℝ) (f : Fin 3 → Bool) : ℝ :=
  ∑ i, weights D b i * if f i then 1 else 0

theorem realized {V A : Type} [DecidableEq A] {u v : A → V} {s : V} {t : Fin 3 → V}
    (R : Routing u v s t) (a : A) :
    ∃ f, routingLoad u v (weights D b) R a = load D b f := by
  refine ⟨fun i => decide ((R i).flow a = 1),?_⟩
  unfold routingLoad load
  apply Finset.sum_congr rfl
  intro i _
  rcases (R i).flow_eq_zero_or_one a with hi|hi <;> simp [hi]

/-- Only finitely many routed loads have to be checked. Whenever a
continuous perturbation is small enough, any routing meeting the weak
test on the perturbed data meets the original test. -/
theorem finite_change {A : Type} [Fintype A] (x : ℝ → A → ℝ)
    (continuous : ∀ a, Continuous (fun y => x y a)) (D b c : ℝ) :
    ∀ᶠ y : ℝ in 𝓝 c, ∀ a f, |load D b f - x y a| ≤ D → |load D b f - x c a| ≤ D := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun f => ?_
  by_cases h : |load D b f - x c a| ≤ D
  · exact Eventually.of_forall fun _ _ => h
  have hc : Continuous (fun y => |load D b f - x y a|) :=
    (continuous_const.sub (continuous a)).abs
  exact (hc.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))).mono
    fun _ hq hle => False.elim (not_lt.mpr hle hq)

theorem scale {A : Type} [Fintype A] (x : A → ℝ) (b : ℝ) (tight support : Bool)
    (hD : 0 < D) (hc : 0 < c) (hr : 0 < r) :
    ∃ q : ℝ, 1 ≤ q ∧ (q-1)*(2*D+c) ≤ r ∧ (tight = true ∨ 1 < q) ∧
      ∀ a f, Fits tight support D (q*x a) (load D b f) →
        Fits tight support D (x a) (load D b f) := by
  cases tight
  case true =>
    refine ⟨1,le_rfl,by simpa using hr.le,Or.inl rfl,?_⟩
    simp
  case false =>
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
      (finite_change (fun q a => q*x a) (fun _ => continuous_id.mul continuous_const) D b 1)
    have hd : 0 < 2*D+c := by positivity
    let z := min (δ/2) (r/(2*D+c))
    have hz : 0 < z := lt_min (by positivity) (by positivity)
    have hz' : z < δ := (min_le_left _ _).trans_lt (by linarith)
    have hu : z*(2*D+c) ≤ r := (le_div_iff₀ hd).mp (min_le_right _ _)
    have dist : dist (1+z) (1:ℝ) < δ := by
      simpa [Real.dist_eq,abs_of_pos hz] using hz'
    refine ⟨1+z,by linarith,by simpa using hu,Or.inr (by linarith),?_⟩
    intro a f hv
    refine ⟨by simpa using h dist a f hv.1,by simp,fun hs hzero => hv.2.2 hs ?_⟩
    rw [hzero,mul_zero]

/-- Each step increases the reference light mass by r ≤ c in the
contrapositive. In implication form, a larger reference mass suffices. -/
theorem step (hD : 0 < D) (hc : 0 < c) (hr : 0 < r) (hl : r ≤ c)
    (solve : Claim tight support D b (c+r)) : Claim tight support D b c := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  obtain ⟨q,hq,hsmall,big,keep⟩ := scale x b tight support hD hc hr
  obtain ⟨P,hP⟩ := solve _ _ (tail u s t) (head v s) (left s) (dest t) (supply x D c r q)
    (ranked s t dag) (injective inj) (separate s t)
    (balance u v s t hD hc hr hl hq hsmall hx)
  rcases (P 2).flow_eq_zero_or_one (gate 5) with leftOnly|rightOnly
  · have huse := last_gate P 2
    simp [leftOnly] at huse
    have hocc (j : Fin 6) (hj : j = 0 ∨ j = 1) :
        0 < routingLoad (tail u s t) (head v s) (weights D b) P (gate j) := by
      have h := hP (gate j)
      have he : supply x D c r q (gate j) = q*D := by
        rcases hj with rfl|rfl <;> simp [supply]
      rw [he] at h
      rcases big with hs|hq'
      · have hh := (abs_lt.mp (h.2.1 hs)).1
        nlinarith
      · have hh := (abs_le.mp h.1).1
        nlinarith
    obtain ⟨R,hR⟩ := first_route P D b dag sep huse hocc
    refine ⟨R,fun a => ?_⟩
    have hp := hP (fst a)
    rw [← hR a] at hp
    obtain ⟨f,hf⟩ := realized (D := D) (b := b) R a
    rw [hf] at hp ⊢
    exact keep a f hp
  · obtain ⟨R,hR⟩ := second_route P D b dag sep rightOnly
    refine ⟨R,fun a => ?_⟩
    rw [hR a]
    exact hP (snd a)

/-- The same routing demand and the same radius, with less reference flow at
the light destination. The step preserves strictness and support separately. -/
theorem downward {y : ℝ} (hD : 0 < D) (hc : 0 < c) (hy : c ≤ y)
    (solve : Claim tight support D b y) : Claim tight support D b c := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/c) (by norm_num : (1:ℝ) < 2)
  have hi : y ≤ 2^n*c := ((div_lt_iff₀ hc).mp hn).le
  clear hn
  induction n generalizing c with
  | zero =>
    simp at hi
    exact (le_antisymm hy hi).symm ▸ solve
  | succ n ih =>
    by_cases h : 2*c ≤ y
    · have h' : y ≤ 2^n*(c+c) := by
        rw [pow_succ] at hi
        linarith
      exact step hD hc hc le_rfl (ih (by positivity) (by linarith) h')
    rcases hy.eq_or_lt with he|he
    · exact he.symm ▸ solve
    have hs : Claim tight support D b (c + (y-c)) := by simpa using solve
    exact step hD hc (sub_pos.mpr he) (by linarith) hs

end Msverify.K3.Amplify
