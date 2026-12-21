import StepCovariance
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n : ℕ} {α : Type} {B : Finset α} {p : α → ℝ} {X : α → Param n}
  {V : Sq n}

def ridge (n : ℕ) := 3*(n:ℝ)^2

theorem regular (hn : 0 < n) : 3*(n:ℝ) ≤ ridge n := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold ridge
  nlinarith

theorem ridgePos (hn : 0 < n) : 0 < ridge n := by unfold ridge; positivity

structure Strong (V : Sq n) : Prop where
  pos : V.PosDef
  lb : ∀ x, ridge n * len x ≤ quad V x

theorem strongStart (hn : 0 < n) : Strong ((ridge n) • (1 : Sq n)) := by
  refine ⟨PosDef.one.smul (ridgePos hn),fun x => ?_⟩
  simp [len,quad,smul_mulVec,dotProduct_smul]

theorem advance (s : Strong V) (d : Draw B p X) : Strong (V + cov B p X) := by
  refine ⟨s.pos.add_posSemidef (covPSD d),fun x => (s.lb _).trans ?_⟩
  rw [quad,quad,add_mulVec,dotProduct_add]
  exact le_add_of_nonneg_right (qnn (covPSD d) _)

def energy (B : Finset α) (p : α → ℝ) (X : α → Param n) (V : Sq n) :=
  ∑ a ∈ B, p a * quad V⁻¹ (X a)

def drift (B : Finset α) (p : α → ℝ) (X : α → Param n) (V : Sq n) :=
  ∑ a ∈ B, p a * len (V⁻¹ *ᵥ X a)

theorem energyBound (hn : 0 < n) (s : Strong V) (d : Draw B p X) : energy B p X V ≤ 1 := by
  refine le_trans (sum_le_sum (s := B) fun a ha => show p a * quad V⁻¹ (X a) ≤ p a from ?_)
    d.law.norm.le
  have b := (inverseLen s.pos s.lb (ridgePos hn) (X a)).trans (d.bound a ha)
  have c : quad V⁻¹ (X a) ≤ 1 := le_of_mul_le_mul_left (by
    rw [mul_one]; linarith [regular hn,show 0 ≤ (n:ℝ) by positivity]) (ridgePos hn)
  exact mul_le_of_le_one_right (d.law.nn a) c

theorem energyLog (hn : 0 < n) (s : Strong V) (d : Draw B p X) :
    energy B p X V ≤ 2 * (log (V + cov B p X).det - log V.det) := by
  classical
  have a := energyBound hn s d
  unfold energy at a ⊢
  rw [← covTrace,gram d] at a ⊢
  exact logStep s.pos _ a

theorem driftTrace (s : Strong V) :
    drift B p X V = ∑ i : Fin n, quad (cov B p X) (V⁻¹ *ᵥ Pi.single i 1) := by
  simp only [drift,lenSum,covQuad,mul_sum]
  rw [sum_comm (s := B)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  rw [← dotSwap s.pos.inv.isHermitian,single_dotProduct,one_mul]

theorem driftBound (hn : 0 < n) (s : Strong V) (d : Draw B p X) :
    3 * drift B p X V ≤ 4 * (V⁻¹.trace - (V + cov B p X)⁻¹.trace) := by
  have small (x : Param n) : 3*quad (cov B p X) x ≤ quad V x := by
    apply le_trans _ (s.lb x)
    linarith only [boundedCov d x,mul_le_mul_of_nonneg_right (regular hn) (lenNN x)]
  rw [driftTrace s,Matrix.trace,Matrix.trace,← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [quad,single_dotProduct,one_mul,Matrix.mulVec_single_one,Matrix.col_apply,
      Matrix.diag_apply] using lowerInv s.pos (covPSD d) small (Pi.single i 1)
end Mass.Bridge
