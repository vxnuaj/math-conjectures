/- An arbitrary exact aggregate mixture need not preserve the mean
or cost when the residuals are put back. -/
import Msverify.ExternalInputs.Chain
import Msverify.EstablishedBounds.General
import Msverify.EstablishedBounds.Separation

namespace Msverify.EstablishedBounds.Restoration
open ExternalInputs

theorem difference {I : Type} [Fintype I] (d e p r : I → ℝ)
    (h : ∑ i, e i * r i = ∑ i, e i * p i) :
    (∑ i, d i * r i) - (∑ i, d i * p i) = ∑ i, (d i - e i) * (r i - p i) := by
  rw [← sub_zero ((∑ i, d i * r i) - _),
    ← sub_self (∑ i, e i * p i), ← h]
  conv_lhs =>
    rhs
    rhs
    rw [h]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

abbrev V := Fin 4
abbrev A := Fin 4
def u : A → V := ![0,0,1,1]
def v : A → V := ![1,1,2,3]
def t : Fin 2 → V := ![2,3]
abbrev R := Routing u v 0 t
def direct : R
  | 0 => ⟨[0,2],by decide,by decide,rfl,rfl,by decide,by decide⟩
  | 1 => ⟨[1,3],by decide,by decide,rfl,rfl,by decide,by decide⟩
def swap : R
  | 0 => ⟨[1,2],by decide,by decide,rfl,rfl,by decide,by decide⟩
  | 1 => ⟨[0,3],by decide,by decide,rfl,rfl,by decide,by decide⟩

noncomputable section
open scoped Classical
def d : Fin 2 → ℝ := ![3,2]
def e : Fin 2 → ℝ := fun _ => 2
def c : A → ℝ := fun a => if a = 1 then 1 else 0
def Y (z : Fin 2 → ℝ) (p : R) := routingLoad u v z p
def x (z : Fin 2 → ℝ) := Y z direct

theorem data :
    C1.Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧ bottomUpRounded d = e ∧
      PositiveDivisibilityChain e ∧ (∀ a, 0 ≤ c a) ∧
      C1.EquationOne u v 0 t d (x d) ∧ C1.EquationOne u v 0 t e (x e) := by
  have hi : Function.Injective t := fun i j => (show ∀ i j, t i = t j → i = j by decide) i j
  have ht : ∀ i, t i ≠ 0 := by decide
  have hd : ∀ i, 0 < d i := by intro i; fin_cases i <;> norm_num [d]
  have he : ∀ i, 0 < e i := by intro; norm_num [e]
  refine ⟨(C1.ranked_iff_acyclic _ _).mp ⟨Fin.val,by decide⟩, hi, ht, hd, ?_, ?_,
    ⟨he,fun i j _ => realDivides_refl 2⟩,fun a => by unfold c; split <;> norm_num,
    (C1.equationOne_iff hi ht).mpr (routingLoad_is_fractional u v (fun i => (hd i).le) direct),
    (C1.equationOne_iff hi ht).mpr (routingLoad_is_fractional u v (fun i => (he i).le) direct)⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [d] at *
  funext i
  cases i using Fin.cases with
  | zero => rw [bottomUpRounded_succ_zero,bottomUpRounded_one]; norm_num [d,e]
  | succ j => rw [bottomUpRounded_succ,bottomUpRounded_one]; fin_cases j; norm_num [d,e]

theorem same : Y e swap = x e := by
  have h (a : A) : (swap 0).flow a + (swap 1).flow a =
      (direct 0).flow a + (direct 1).flow a := by decide +revert
  funext a
  simp only [x,Y,routingLoad,Fin.sum_univ_two,e,← mul_add,← Int.cast_add,h]

theorem price (p : R) : cost c (Y d p) = Y d p 1 := by simp [cost,c]

theorem costs : cost c (x d) = 2 ∧ cost c (Y d swap) = 3 := by
  unfold x
  rw [price,price]
  simp only [Y,routingLoad,Fin.sum_univ_two]
  rw [show (direct 0).flow 1 = 0 by decide,show (direct 1).flow 1 = 1 by decide,
    show (swap 0).flow 1 = 1 by decide,show (swap 1).flow 1 = 0 by decide]
  norm_num [d]

def valid (p : FiniteProbability R) : Prop :=
  p.IsBarycenter (Y e) (x e) ∧
    ∀ r, 0 < p.weight r → ∀ a, |Y e r a - x e a| < e 0

theorem point (r : R) (h : Y e r = x e) : valid (.pure r) := by
  refine ⟨fun a => by simp [h], ?_⟩
  intro q hq a
  have : q = r := by by_contra hn; simp [hn] at hq
  subst q
  rw [h,sub_self,abs_zero]
  norm_num [e]

theorem failure : ∃ p : FiniteProbability R, valid p ∧
    ¬ p.IsBarycenter (Y d) (x d) ∧ cost c (x d) < p.expectation (fun r => cost c (Y d r)) := by
  refine ⟨.pure swap,point _ same,?_,?_⟩
  · intro h
    have hz : Y d swap = x d := funext fun a => by simpa using h a
    have he := costs.2
    rw [hz,costs.1] at he
    norm_num at he
  rw [FiniteProbability.pure_expectation,costs.1,costs.2]
  norm_num

theorem control : ∃ p : FiniteProbability R, valid p ∧
    p.IsBarycenter (Y d) (x d) ∧ cost c (x d) = p.expectation (fun r => cost c (Y d r)) :=
  ⟨.pure direct,point _ rfl,fun a => by simp [x],by simp [x]⟩
end
end Msverify.EstablishedBounds.Restoration
