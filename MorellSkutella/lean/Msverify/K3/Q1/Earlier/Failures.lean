/-
Q1-05, 09, 13 and 13a. Exact words in round 8, with controls.
X2 is mid. The letter b2 has target two. All indices start at zero.
-/
import Msverify.K3.Q1.Earlier.Thread
import Msverify.K3.Q1.Earlier.Split
import Msverify.K3.Q1.Earlier.Position
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


namespace Control

def totals (w : Fin n → Letter) (s : Finset (Fin n)) :=
  (∑ i ∈ s, na (w i), ∑ i ∈ s, ta (w i), ∑ i ∈ s, tf (w i),
   ∑ i ∈ s, ex (w i), ∑ i ∈ s, km (w i), ∑ i ∈ s, n3 (w i))

theorem count_eq {s : Finset (Fin n)} {a b c d e f : ℕ}
    (h : totals w s = (a,b,c,d,e,f)) :
    cnt w s na = a ∧ cnt w s ta = b ∧ cnt w s tf = c ∧
    cnt w s ex = d ∧ cnt w s km = e ∧ cnt w s n3 = f ∧
    cnt w s t = (b : ℝ)+c ∧ bal w s = (b : ℝ)+c-d-e := by
  simp only [totals,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rw [target_eq,bal]
  simp [cnt]

def half : Parameters := ⟨11/12,6/12,by norm_num,by norm_num,by norm_num⟩
def near : Parameters := ⟨11/12,11/12,by norm_num,le_rfl,by norm_num⟩
def fifths : Parameters := ⟨3/5,3/5,by norm_num,le_rfl,by norm_num⟩

def hole : Fin 5 → Letter := ![a3,mid,mid,b2,a3]
def balanced : Fin 5 → Letter := ![a3,mid,b2,mid,a3]
def rival : Fin 6 → Letter := ![a3,mid,b1,mid,b1,a3]
def c1break : Fin 5 → Letter := ![a3,b2,mid,mid,a3]

theorem hole_counts : totals hole univ = (2,6,2,2,2,2) := by decide
theorem balanced_counts : totals balanced univ = (2,6,2,2,2,2) := by decide
theorem rival_counts : totals rival univ = (2,6,2,2,2,2) := by decide
theorem c1_counts : totals c1break univ = (2,6,2,2,2,2) := by decide

theorem hole_ends : Ends hole 4 1 3 3 := by
  constructor <;> first | decide | unfold LastEntry; decide

/-- A strict price pass, but column 2 of ledger three is negative. -/
theorem d1 :
    4 = bal hole univ ∧ hole 1 = mid ∧ C1 hole 1 ∧ C2 hole 1 3 ∧ ¬ C3 hole 1 3 ∧
    star half hole 3 3 ∧ Rows half hole (t1 half hole 4 1 3 3) ∧
    12^2*(t1 half hole 4 1 3 3).rhs = -132 ∧
    12*((t1 half hole 4 1 3 3).atSlot 2).v = -6 ∧
    ¬ (t1 half hole 4 1 3 3).pass := by
  have h1 : C1 hole 1 := by unfold C1; decide
  have h3 : ¬ C3 hole 1 3 := by unfold C3; decide
  have hv : 4 = bal hole univ := by
    norm_num [count_eq hole_counts]
  have hr : 12^2*(t1 half hole 4 1 3 3).rhs = -132 := by
    rw [t1_rhs,R0,← hv]
    have hz : totals hole ∅ = (0,0,0,0,0,0) := by decide
    norm_num [count_eq hole_counts,count_eq hz,half]
  refine ⟨hv,rfl,h1,hole_ends.c2 h1,h3,(t1_price (l := 4) (e := 1)).mp ?_,t1_rows hole_ends,hr,?_,?_⟩
  · linarith
  · rw [t1_hole hole_ends (i := 2) rfl (by decide) (by decide)]
    norm_num [half]
  exact fun h => h3 ((t1_iff hole_ends).mp h).2.2.1

/-- The same RHS and a repaired block on the very same word. -/
theorem d1_repair :
    Rows half hole (master half hole 4 {3}) ∧ (master half hole 4 {3}).pass ∧
      12^2*(master half hole 4 {3}).rhs = -132 := by
  have hs : Span hole {3} := ⟨3,Iic 2,rfl,.inr ⟨2,rfl,rfl⟩,by decide,by decide⟩
  have hc : Covers hole {3} := by unfold Covers; decide
  have he := d1.1
  have hr : 12^2*(master half hole 4 {3}).rhs = -132 := by
    rw [master_rhs hc,R0,← he]
    have hz : totals hole {3} = (0,0,2,0,0,0) := by decide
    norm_num [count_eq hole_counts,count_eq hz,half]
  exact ⟨master_rows hole_ends.last hs,⟨master_cols hole_ends.last,by linarith⟩,hr⟩

theorem balanced_ends : Ends balanced 4 1 2 2 := by
  constructor <;> first | decide | unfold LastEntry; decide

/-- T1 success and Q1-13a failure coexist. Each outside boundary
loses a target-three anchor from the central all-ferry span. -/
theorem concentration :
    bal balanced univ = 4 ∧ cnt balanced (side balanced false) t = 3 ∧
    cnt balanced (side balanced true) t = 3 ∧ Span balanced {2} ∧ Covers balanced {2} ∧
    cnt balanced {2} n3 = 0 ∧ cnt balanced univ n3 = 2 ∧
    ¬ (cnt balanced univ n3 - 1 ≤ cnt balanced {2} n3) ∧
    (t1 near balanced 4 1 2 2).pass ∧ 12^2*(t1 near balanced 4 1 2 2).rhs = -12 := by
  have hp : side balanced false = {0} := by decide
  have hs : side balanced true = {4} := by decide
  have h1 : C1 balanced 1 := by unfold C1; decide
  have h3 : C3 balanced 1 2 := by unfold C3; decide
  have hsp : Span balanced {2} := ⟨2,Iic 1,rfl,.inr ⟨1,rfl,rfl⟩,by decide,by decide⟩
  have hc : Covers balanced {2} := by unfold Covers; decide
  have hr : 12^2*(t1 near balanced 4 1 2 2).rhs = -12 := by
    rw [t1_rhs,R0]
    have hz : totals balanced ∅ = (0,0,0,0,0,0) := by decide
    norm_num [count_eq balanced_counts,count_eq hz,near]
  refine ⟨?_,?_,?_,hsp,hc,?_,?_,?_,(t1_iff balanced_ends).mpr
    ⟨h1,balanced_ends.c2 h1,h3,(t1_price (l := 4) (e := 1)).mp ?_⟩,hr⟩
  all_goals
    have hL : totals balanced {0} = (1,3,0,0,0,1) := by decide
    have hR : totals balanced {4} = (1,3,0,0,0,1) := by decide
    have hM : totals balanced {2} = (0,0,2,0,0,0) := by decide
    first | linarith | norm_num [hp,hs,count_eq hL,count_eq hR,count_eq hM,count_eq balanced_counts]

/-- T1's price can fail even with all three positional conditions. -/
theorem rival_prices :
    bal rival univ = 4 ∧ Ends rival 5 1 2 4 ∧ C1 rival 1 ∧ C2 rival 1 4 ∧ C3 rival 1 2 ∧
    (t1 near rival 5 1 2 4).cols ∧ 12^2*(t1 near rival 5 1 2 4).rhs = 120 ∧
    ¬ (t1 near rival 5 1 2 4).pass ∧ Rows near rival (allHigh near rival {4,5}) ∧
    (allHigh near rival {4,5}).pass ∧ 12^2*(allHigh near rival {4,5}).rhs = -23 := by
  have h : Ends rival 5 1 2 4 := by
    constructor <;> first | decide | unfold LastEntry; decide
  have h1 : C1 rival 1 := by unfold C1; decide
  have h3 : C3 rival 1 2 := by unfold C3; decide
  have hs : Span rival {4,5} := ⟨5,Iic 3,rfl,.inr ⟨3,rfl,rfl⟩,by decide,by decide⟩
  have hi : Ioo (2 : Fin 6) 4 = {3} := by decide
  have hr : 12^2*(t1 near rival 5 1 2 4).rhs = 120 := by
    rw [t1_rhs,R0,hi]
    have hz : totals rival {3} = (0,0,0,1,1,0) := by decide
    norm_num [count_eq rival_counts,count_eq hz,near]
  have h2 : 12^2*(allHigh near rival {4,5}).rhs = -23 := by
    rw [high_rhs]
    have hz : totals rival {4,5} = (1,3,1,0,0,1) := by decide
    norm_num [count_eq hz,near,D,d,G]
  refine ⟨?_,h,h1,h.c2 h1,h3,t1_cols h h1 h3,hr,?_,window_rows hs _ _,
    ⟨window_cols _ _ _,by linarith⟩,h2⟩
  · norm_num [count_eq rival_counts]
  intro hx
  linarith [hx.2]

/-- Read literally, universal T0 coverage of anchored C1 failures
would be stronger than the T0 criterion. -/
theorem c1_warning :
    bal c1break univ = 4 ∧ cnt c1break univ na = 2 ∧ Ends c1break 4 2 1 1 ∧
    c1break 0 = a3 ∧ c1break 4 = a3 ∧ ¬ C1 c1break 2 ∧ 12^2*(t0 near c1break 4).rhs = 120 ∧
    ¬ (t0 near c1break 4).pass := by
  have h : Ends c1break 4 2 1 1 := by
    constructor <;> first | decide | unfold LastEntry; decide
  have hr : 12^2*(t0 near c1break 4).rhs = 120 := by
    rw [t0_rhs,R0]
    norm_num [count_eq c1_counts,near]
  refine ⟨?_,?_,h,rfl,rfl,by unfold C1; decide,hr,fun he => by linarith [he.2]⟩
  all_goals
    norm_num [count_eq c1_counts]

end Control

end
end Msverify.K3.Q1.Earlier
