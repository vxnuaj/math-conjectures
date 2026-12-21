import Ferrers.Exponent
import Ferrers.Consequences
import Ferrers.Attainment

noncomputable section
open Finset
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

def ratio (w : ∀ i, V i → ℝ) (P : Rel V) := mass w P / mass w (fun _ => False)

/-- The original tree assertion. P is the missing family. -/
def Claim (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V) (P : Rel V) :=
  let h := density (normal w hw) o univ P
  ratio w P ≤ h ∧ (ratio w P = h ↔ h = 0 ∨ Ample univ P)

/-- Apply the box induction to the normalized tree weights. -/
theorem transfer (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V)
    (g : I → ℝ) (rates : Rates (normal w hw) g)
    (P : Rel V) :
    Claim w hw o P ∧
    (0 < density (normal w hw) o univ P → ¬Ample univ P →
      ratio w P / density (normal w hw) o univ P ≤ 1 - ∏ i, g i) := by
  let p := normal w hw
  have hg := fun i => (rates i).1
  have reduction (Q : Rel V) : ratio w Q = minor p o univ Q := bridge w hw o Q
  have supp : Supported univ P := fun x y he => by
    rw [show x = y from funext fun i => he i (mem_univ _)]
  by_cases hp : 0 < density p o univ P
  · have e : Hbox p o univ P = density p o univ P := Hbox_eq w hw o P
    have res := from_slices _ _ _ (all_slices p o g rates) hg _ _ supp (hp.trans_eq e.symm)
    rw [e] at res
    rcases res with ⟨ok,eq⟩ | ⟨bad,loss⟩
    · have he := (reduction P).trans eq
      exact ⟨⟨he.le, iff_of_true he (Or.inr ok)⟩, fun _ no => (no ok).elim⟩
    · rw [← reduction P] at loss
      have lt : ratio w P < density p o univ P :=
        (div_lt_one hp).mp (loss.trans_lt (sub_lt_self _ (prod_pos fun i _ => hg i)))
      exact ⟨⟨lt.le, iff_of_false lt.ne (not_or.mpr ⟨hp.ne',bad⟩)⟩, fun _ _ => loss⟩
  · have hz := le_antisymm (le_of_not_gt hp) (density_nonneg p o univ P)
    have hz' : ratio w P = density p o univ P := by
      rw [ratio, zero_case w p o P hp, zero_div, hz]
    exact ⟨⟨hz'.le, iff_of_true hz' (Or.inl hz)⟩, fun h => (hp h).elim⟩

/-- Unconditional case of the original claim, including singleton axes. -/
theorem zero_density (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V)
    (P : Rel V) (hz : density (normal w hw) o univ P = 0) : Claim w hw o P := by
  have e : ratio w P = density (normal w hw) o univ P := by
    rw [ratio, zero_case w _ _ _ (not_lt.mpr hz.le), zero_div, hz]
  exact ⟨e.le, iff_of_true e (Or.inl hz)⟩

/-- Full weighted bound and equality criterion, including zero line products. -/
theorem colorful_ferrers (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V)
    (P : Rel V) : Claim w hw o P := by
  obtain ⟨g,hg⟩ := rates_exist (normal w hw)
  exact (transfer w hw o g hg P).1

/-- The largest strict ratio is realized by two omitted points. -/
theorem sharp_gap [Nontrivial I] [∀ i, Nontrivial (V i)] (w : ∀ i, V i → ℝ)
    (hw : ∀ i a, 0 < w i a) (o : Point V) :
    let q := normal w hw
    let h := density q o univ
    ∃ (g : I → ℝ) (y : Fin 2 → Point V), Law.Code y ∧
      (∀ i, 0 < g i ∧ g i ≤ 1 ∧ y 0 i ≠ y 1 i ∧ g i = q.odds i (y 0 i) (y 1 i) ∧
        ∀ a b, a ≠ b → g i ≤ q.odds i a b) ∧
      0 < h (fun z => z ∈ Set.range y) ∧
      ratio w (fun z => z ∈ Set.range y) / h (fun z => z ∈ Set.range y) = 1 - ∏ i, g i ∧
      1 - ∏ i, g i < 1 ∧
      ∀ P, 0 < h P → ratio w P / h P < 1 → ratio w P / h P ≤ 1 - ∏ i, g i := by
  obtain ⟨g,y,code,mins,pos,eq⟩ := sharp_tree o w hw
  refine ⟨g,y,code,mins,pos,eq,sub_lt_self _ (prod_pos fun i _ => (mins i).1),?_⟩
  intro P hp lt
  have rates : Rates (normal w hw) g :=
    fun i => ⟨(mins i).1,(mins i).2.1,(mins i).2.2.2.2⟩
  obtain ⟨h,le⟩ := transfer w hw o g rates P
  exact le hp fun ample => ((div_lt_one hp).mp lt).ne (h.2.mpr (Or.inr ample))

/-- A specified failing binary restriction, with repeated labels costing one. -/
theorem witness_gap (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o x y : Point V)
    (P : Rel V) (hp : 0 < density (normal w hw) o univ P) (bad : ¬Pass x y univ P) :
    ratio w P / density (normal w hw) o univ P ≤ 1 - price (normal w hw) x y univ := by
  apply le_of_not_gt
  intro high
  have supp : Supported univ P := fun u v he => by
    rw [show u = v from funext fun i => he i (mem_univ _)]
  apply bad
  apply high_pass (normal w hw) o x y univ P supp
  rw [High,Hbox_eq,← bridge w hw o]
  exact ⟨hp,high⟩
end Ferrers

