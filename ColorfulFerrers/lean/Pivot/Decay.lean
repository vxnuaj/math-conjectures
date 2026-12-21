import Pivot.Potential

/-! A pivot step pays for its edits by the drop of the fourth root of the energy. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (w : Dist (Cell X Y Z))

def rootEnergy (P : Arr X Y Z) : ℝ := Real.sqrt (Real.sqrt (energy w P))

theorem root_four (P : Arr X Y Z) : rootEnergy w P ^ 4 = energy w P := by
  have h : 0 ≤ energy w P := w.nonneg fun _ => w.mass_nn _
  rw [rootEnergy, show (4:ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt h]

theorem root_positive (hw : ∀ p, 0 < w.p p) {P : Arr X Y Z} {p q : Cell X Y Z}
    (h : Opp P p q) : 0 < rootEnergy w P := by
  have he : 0 < energy w P :=
    (mul_pos (hw p) ((hw q).trans_le (w.atom_le h))).trans_le
      (w.single (f := fun p => w.mass (Opp P p)) (fun _ => w.mass_nn _) p)
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr he)

/-- The fourth-power tangent inequality, written without any division by a root. -/
theorem root_drop (P Q : Arr X Y Z) (ht : 0 < rootEnergy w P)
    (h : rootEnergy w P ^ 3 * cost w P Q < 16 * (energy w P - energy w Q)) :
    cost w P Q < 64 * (rootEnergy w P - rootEnergy w Q) := by
  rw [← root_four w P, ← root_four w Q] at h
  apply lt_of_mul_lt_mul_left _ (pow_nonneg ht.le 3)
  have g (t u : ℝ) : t^4 - u^4 ≤ 4 * t^3 * (t-u) := by
    nlinarith only [mul_nonneg (sq_nonneg (t-u))
      (add_nonneg (sq_nonneg (t+u)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg t)))]
  linarith only [h, g (rootEnergy w P) (rootEnergy w Q)]

theorem cost_triangle (P Q R : Arr X Y Z) : cost w P R ≤ cost w P Q + cost w Q R := by
  exact w.mass_add (P := fun p => ¬(P p ↔ R p)) (Q := fun p => ¬(P p ↔ Q p))
    (R := fun p => ¬(Q p ↔ R p)) fun _ h => by tauto

theorem cut_strict (P : Arr X Y Z) (p : Cell X Y Z)
    (h : cost w P (cut P p) < 64 * (rootEnergy w P - rootEnergy w (cut P p))) :
    univ.filter (cut P p) ⊂ univ.filter P := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq =>
    mem_filter.mpr ⟨mem_univ q,(mem_filter.mp hq).2.1⟩,?_⟩
  intro e
  have eq : cut P p = P := by
    funext q
    have he : q ∈ univ.filter (cut P p) ↔ q ∈ univ.filter P := by rw [e]
    exact propext (by simpa using he)
  rw [eq,sub_self,mul_zero] at h
  exact (w.mass_nn _).not_gt h

/-- Local cut preservation, gain control, and pruning imply a global repair.
The induction uses the proper subset of occupied cells left by the chosen cut. -/
theorem primal_repair_root (hw : ∀ p, 0 < w.p p)
    (hcut : ∀ S : Arr X Y Z, Good S → ∀ p, Good (cut S p))
    (hgain : ∀ S : Arr X Y Z, Good S → 2 * gains w S ≤ wedges w S)
    (hprune : ∀ S : Arr X Y Z, Good S → ∀ t : ℝ, 0 < t →
      ∃ E : Arr X Y Z, w.mass E ≤ 6*t ∧
        ∀ p q, Opp S p q → ¬ E q → t^3 ≤ w.mass (Opp S p))
    (P : Arr X Y Z) (hP : Good P) :
    ∃ Q, Good Q ∧ (∀ p q, ¬ Opp Q p q) ∧ (∀ p, Q p → P p) ∧ cost w P Q ≤ 64 * rootEnergy w P := by
  generalize hs : univ.filter P = s
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases done : ∀ p q, ¬ Opp P p q
    · refine ⟨P,hP,done,fun _ h => h,?_⟩
      simp only [cost,iff_self,not_true,Dist.mass,if_false,Dist.const]
      unfold rootEnergy
      positivity
    push Not at done
    obtain ⟨p,q,h⟩ := done
    have ht := root_positive w hw h
    have low := wedge_lower w P _ ht (root_four w P) (hprune P hP _ ht)
    obtain ⟨a,ha⟩ := select_pivot w P _ ht (root_four w P) low (hgain P hP)
    have drop := root_drop w P (cut P a) ht ha
    have sub : univ.filter (cut P a) ⊂ s := hs ▸ cut_strict w P a drop
    obtain ⟨Q,hQ,hopp,hsub,hcost⟩ := ih _ sub _ (hcut P hP a) rfl
    refine ⟨Q,hQ,hopp,fun q h => (hsub q h).1,(cost_triangle w P (cut P a) Q).trans ?_⟩
    linarith only [drop,hcost]

theorem primal_repair (hw : ∀ p, 0 < w.p p)
    (hcut : ∀ S : Arr X Y Z, Good S → ∀ p, Good (cut S p))
    (hgain : ∀ S : Arr X Y Z, Good S → 2 * gains w S ≤ wedges w S)
    (hprune : ∀ S : Arr X Y Z, Good S → ∀ t : ℝ, 0 < t →
      ∃ E : Arr X Y Z, w.mass E ≤ 6*t ∧
        ∀ p q, Opp S p q → ¬ E q → t^3 ≤ w.mass (Opp S p))
    (P : Arr X Y Z) (hP : Good P) :
    ∃ Q, Good Q ∧ (∀ p q, ¬ Opp Q p q) ∧ (∀ p, Q p → P p) ∧ cost w P Q ^ 4 ≤ (64:ℝ)^4 * energy w P := by
  obtain ⟨Q,hQ,hop,hsub,h⟩ := primal_repair_root w hw hcut hgain hprune P hP
  refine ⟨Q,hQ,hop,hsub,(pow_le_pow_left₀ (w.mass_nn _) h 4).trans_eq ?_⟩
  rw [mul_pow,root_four]

end Ferrers.Stab.Pivot
