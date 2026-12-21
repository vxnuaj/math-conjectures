/-
Q1-09 and Q1-13. Exact mode and split comparisons, with the
actual suffix, gap, block interfaces and legal row families.
-/
import Msverify.K3.Q1.Earlier.Failures
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

namespace Control

def tailWord : Fin 7 → Letter := ![a3,a3,mid,a1,a1,a1,a1]
def tailRange : Finset (Fin 7) := {3,4,5,6}

theorem d2 :
    bal tailWord univ = 8 ∧ side tailWord true = tailRange ∧
    cnt tailWord tailRange t = 4 ∧
    Rows near tailWord (allHigh near tailWord tailRange) ∧
    (allHigh near tailWord tailRange).cols ∧
    12^2*(allHigh near tailWord tailRange).rhs = 736 ∧
    ¬ (allHigh near tailWord tailRange).pass ∧
    Rows near tailWord (position near tailWord true tailRange) ∧
    12^2*(position near tailWord true tailRange).rhs = -276 ∧
    (position near tailWord true tailRange).pass := by
  have hw : totals tailWord univ = (6,10,0,1,1,2) := by decide
  have ht : totals tailWord tailRange = (4,4,0,0,0,0) := by decide
  have hs : Span tailWord tailRange :=
    ⟨6,Iic 2,rfl,.inr ⟨2,rfl,rfl⟩,by decide,by decide⟩
  have hl : 12^2*(allHigh near tailWord tailRange).rhs = 736 := by
    rw [high_rhs]
    norm_num [count_eq ht,near,D,d,G]
  have hprice : ∑ i ∈ tailRange, credit near true (tailWord i) = 4*(1+near.alpha) := by
    have hc : ∀ i ∈ tailRange, tailWord i = a1 := by decide
    have he : tailRange.card = 4 := by decide
    calc
      _ = ∑ _ ∈ tailRange, (1+near.alpha) := by
        apply sum_congr rfl
        intro i hi
        rw [hc i hi,credit,show mode true a1 = false by decide]
        norm_num [price,wt,d,near,t,A]
      _ = _ := by simp [he]; ring
  have hr : 12^2*(position near tailWord true tailRange).rhs = -276 := by
    rw [position_rhs,hprice]
    norm_num [D,d,near]
  refine ⟨?_,by decide,?_,window_rows hs _ _,window_cols _ _ _,hl,?_,window_rows hs _ _,
    hr,⟨window_cols _ _ _,by linarith⟩⟩
  · norm_num [count_eq hw]
  · norm_num [count_eq ht]
  intro h
  linarith [h.2]

def gapWord : Fin 8 → Letter := ![mid,b1,mid,mid,b2,a1,a3,a3]
def broad : Finset (Fin 8) := {1,2,3,4}
def pieces : List (Finset (Fin 8)) := [{1},{4}]
def oldThreshold (c a b g : ℝ) := 3*c + a + 2*b < b*g

theorem gap_indices :
    Ends gapWord 7 0 1 4 ∧
    (∀ i ∈ Ioo (1 : Fin 8) 4, active (gapWord i) = false) ∧
    out (gapWord 3) = true ∧ (∀ i ∈ Ioo (1 : Fin 8) 4, i ≤ 3) ∧
    cnt gapWord (Ioo 1 4) ex = 2 ∧
    broad = Iic 4 \ Iic 0 ∧ pieces = [Iic 1 \ Iic 0,Iic 4 \ Iic 3] := by
  have ht : totals gapWord (Ioo 1 4) = (0,0,0,2,2,0) := by decide
  refine ⟨?_,by decide,rfl,by decide,by norm_num [count_eq ht],by decide,by decide⟩
  constructor <;> first | decide | unfold LastEntry; decide

theorem d3 :
    bal gapWord univ = 4 ∧ Covers gapWord broad ∧
    5^2*(t0 fifths gapWord 7).rhs = 5 ∧
    Rows fifths gapWord (master fifths gapWord 7 broad) ∧
    (master fifths gapWord 7 broad).cols ∧ 5^2*(master fifths gapWord 7 broad).rhs = 5 ∧
    ¬ (master fifths gapWord 7 broad).pass ∧
    Rows fifths gapWord (multi fifths gapWord 7 pieces) ∧
    5^2*(multi fifths gapWord 7 pieces).rhs = -10 ∧ (multi fifths gapWord 7 pieces).pass ∧
    ¬ oldThreshold 5 3 3 (cnt gapWord (Ioo 1 4) ex) ∧
    ¬ ((multi fifths gapWord 7 pieces).rhs < (master fifths gapWord 7 broad).rhs ↔
       oldThreshold 5 3 3 (cnt gapWord (Ioo 1 4) ex)) := by
  obtain ⟨h,ha,_,_,hg,hb,hp⟩ := gap_indices
  have hw : totals gapWord univ = (3,7,3,3,3,2) := by decide
  have hs : totals gapWord broad = (0,0,3,2,2,0) := by decide
  have hc : Covers gapWord broad := by unfold Covers; decide
  have hi : Span gapWord broad :=
    ⟨4,Iic 0,rfl,.inr ⟨0,rfl,rfl⟩,by decide,hb⟩
  have hj : Span gapWord {1} := ⟨1,Iic 0,rfl,.inr ⟨0,rfl,rfl⟩,by decide,by decide⟩
  have hk : Span gapWord {4} := ⟨4,Iic 3,rfl,.inr ⟨3,rfl,rfl⟩,by decide,by decide⟩
  have hr : 5^2*(master fifths gapWord 7 broad).rhs = 5 := by
    rw [master_rhs hc,R0]
    norm_num [fifths,count_eq hw,count_eq hs]
  have he : Ioc (1 : Fin 8) 3 = Ioo 1 4 := by decide
  have hx : 5^2*(multi fifths gapWord 7 pieces).rhs = -10 := by
    have ht := split_rhs fifths 7 (w := gapWord) (r := Iic 0) (i := 1) (e := 3) (b := 4)
      (by decide) (by decide) (by decide) (by rw [he]; exact ha)
    rw [← hp,← hb,he,hg,show fifths.beta = 3/5 by rfl] at ht
    linarith
  have hn : ¬ oldThreshold 5 3 3 (cnt gapWord (Ioo 1 4) ex) := by
    rw [hg]
    norm_num [oldThreshold]
  refine ⟨?_,hc,?_,master_rows h.last hi,master_cols h.last,hr,?_,
    multi_rows h.last ?_,hx,⟨multi_cols h.last (by decide),by linarith⟩,hn,?_⟩
  · norm_num [count_eq hw]
  · rw [t0_rhs,R0]; norm_num [count_eq hw,fifths]
  · intro hh; linarith [hh.2]
  · simp [pieces,hj,hk]
  intro hiff
  exact hn (hiff.mp (by linarith))

/-- The gap between the two ferries of the T1 price control
has one mid exit. Splitting there changes no price. -/
theorem neutral :
    (multi near rival 5 [{2},{4}]).rhs = (master near rival 5 {2,3,4}).rhs := by
  have h := split_rhs near 5 (w := rival) (r := Iic 1) (i := 2) (e := 3) (b := 4)
    (by decide) (by decide) (by decide) (by decide)
  have ht : totals rival (Ioc 2 3) = (0,0,0,1,1,0) := by decide
  rw [show Iic (2 : Fin 6) \ Iic 1 = {2} by decide,
      show Iic (4 : Fin 6) \ Iic 3 = {4} by decide,
      show Iic (4 : Fin 6) \ Iic 1 = {2,3,4} by decide] at h
  norm_num [count_eq ht] at h
  exact sub_eq_zero.mp h

end Control

end
end Msverify.K3.Q1.Earlier
