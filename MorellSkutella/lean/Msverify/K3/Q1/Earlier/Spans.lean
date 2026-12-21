/-
Exact master-span controls. Four short words are the omitted
length-seven templates of round 8 §10. The long word is the hard
ordered example used by the later all-length proof.
-/
import Msverify.K3.Q1.Earlier.Failures
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

namespace Control

def seven1 : Fin 7 → Letter := ![a2,b1,mid,b1,b1,mid,a3]
def seven2 : Fin 7 → Letter := ![a3,mid,a2,mid,b1,b1,b1]
def seven3 : Fin 7 → Letter := ![b1,a2,mid,b1,b1,mid,a3]
def seven4 : Fin 7 → Letter := ![b1,b1,b1,mid,a2,mid,a3]

def Check (w : Fin 7 → Letter) (s : Finset (Fin 7)) (r : ℝ) :=
  bal w univ = 4 ∧ Covers w s ∧ Rows near w (master near w 6 s) ∧
    (master near w 6 s).pass ∧ 12^2*(master near w 6 s).rhs = r

theorem check_seven {w : Fin 7 → Letter} {s} {k : ℕ} {r : ℝ}
    (hw : totals w univ = (2,5,3,2,2,1)) (hl : out (w 6) = false)
    (hc : Covers w s) (hs : Span w s)
    (he : cnt w s ex = k) (hn : cnt w s n3 = 0)
    (hr : 132*(k : ℝ)-144 = r) (hr' : r < 0) : Check w s r := by
  have hv : bal w univ = 4 := by norm_num [count_eq hw]
  have hlast : LastEntry w 6 := ⟨hl,fun i _ => by omega⟩
  have hrhs : 12^2*(master near w 6 s).rhs = r := by
    rw [master_rhs hc,R0,he,hn,← hr]
    norm_num [count_eq hw,near]
    ring
  exact ⟨hv,hc,master_rows hlast hs,⟨master_cols hlast,by linarith⟩,hrhs⟩

theorem gate_words :
    Check seven1 (Iic 4) (-12) ∧
    Check seven2 (Iic 6 \ Iic 1) (-12) ∧
    Check seven3 (Iic 4) (-12) ∧
    Check seven4 (Iic 2) (-144) ∧
    Check seven2 (Iic 6 \ Iic 3) (-144) := by
  have h1 : totals seven1 (Iic 4) = (1,2,3,1,1,0) := by decide
  have h2 : totals seven2 (Iic 6 \ Iic 1) = (1,2,3,1,1,0) := by decide
  have h3 : totals seven3 (Iic 4) = (1,2,3,1,1,0) := by decide
  have h4 : totals seven4 (Iic 2) = (0,0,3,0,0,0) := by decide
  have h5 : totals seven2 (Iic 6 \ Iic 3) = (0,0,3,0,0,0) := by decide
  refine ⟨check_seven (k := 1) (by decide) rfl (by unfold Covers; decide)
      (leftSpan rfl) ?_ ?_ (by norm_num) (by norm_num),
    check_seven (k := 1) (by decide) rfl (by unfold Covers; decide)
      ⟨6,Iic 1,rfl,.inr ⟨1,rfl,rfl⟩,by decide,rfl⟩ ?_ ?_ (by norm_num) (by norm_num),
    check_seven (k := 1) (by decide) rfl (by unfold Covers; decide)
      (leftSpan rfl) ?_ ?_ (by norm_num) (by norm_num),
    check_seven (k := 0) (by decide) rfl (by unfold Covers; decide)
      (leftSpan rfl) ?_ ?_ (by norm_num) (by norm_num),
    check_seven (k := 0) (by decide) rfl (by unfold Covers; decide)
      ⟨6,Iic 3,rfl,.inr ⟨3,rfl,rfl⟩,by decide,rfl⟩ ?_ ?_ (by norm_num) (by norm_num)⟩
  all_goals norm_num [count_eq h1,count_eq h2,count_eq h3,count_eq h4,count_eq h5]

def hard : Fin 10 → Letter := ![a3,mid,b1,mid,a3,mid,b1,b1,mid,a3]
def inside : Finset (Fin 10) := Iic 7 \ Iic 1

theorem hard_ends : Ends hard 9 1 2 7 := by
  constructor <;> first | decide | unfold LastEntry; decide

theorem hard_counts : totals hard univ = (3,9,3,4,4,3) := by decide
theorem inside_counts : totals hard inside = (1,3,3,2,2,1) := by decide

theorem hard_ranges {s} (hs : Span hard s) (hc : Covers hard s) :
    s = Iic 7 ∨ s = Iic 9 ∨ s = inside ∨ s = Iic 9 \ Iic 1 := by
  obtain ⟨b,r,hb,hr,_,rfl⟩ := hs
  have he : b = 7 ∨ b = 9 := by
    have h := mem_Iic.mp (mem_sdiff.mp (hc 7 rfl)).1
    exact (show ∀ i, 7 ≤ i → out (hard i) = false → i = 7 ∨ i = 9 by decide) b h hb
  rcases hr with rfl | ⟨e,hx,rfl⟩
  · rcases he with rfl | rfl <;> simp
  have he' : e = 1 := by
    have h := (mem_sdiff.mp (hc 2 rfl)).2
    exact (show ∀ i, (2 : Fin 10) ∉ Iic i → out (hard i) = true → i = 1 by decide) e h hx
  subst e
  rcases he with rfl | rfl
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr rfl))

/-- Failure of *all* all-ferry spans on this actual word, including
both possible starts and both possible ends. -/
theorem hard_prices {s} (hs : Span hard s) (hc : Covers hard s) :
    241 ≤ 12^2*(master near hard 9 s).rhs := by
  have h1 : totals hard (Iic 7) = (2,6,3,3,3,2) := by decide
  have h2 : totals hard (Iic 9) = (3,9,3,4,4,3) := by decide
  have h4 : totals hard (Iic 9 \ Iic 1) = (2,6,3,3,3,2) := by decide
  rw [master_rhs hc,R0]
  rcases hard_ranges hs hc with rfl | rfl | rfl | rfl <;>
    norm_num [count_eq hard_counts,count_eq inside_counts,count_eq h1,count_eq h2,count_eq h4,near]

theorem hard_no_master {s} (hs : Span hard s) (hc : Covers hard s) :
    ¬ (master near hard 9 s).pass := fun h => by linarith [h.2,hard_prices hs hc]

theorem hard_concentration :
    bal hard univ = 4 ∧ cnt hard (side hard false) t = 3 ∧ cnt hard (side hard true) t = 3 ∧
    Span hard inside ∧ Covers hard inside ∧ cnt hard inside n3 = 1 ∧
    cnt hard univ n3 = 3 ∧ ¬ (cnt hard univ n3-1 ≤ cnt hard inside n3) ∧
    1+2*near.beta-near.alpha < cnt hard univ na*(3*near.beta-near.alpha) := by
  have hp : totals hard (side hard false) = (1,3,0,0,0,1) := by decide
  have ht : totals hard (side hard true) = (1,3,0,0,0,1) := by decide
  have hv : bal hard univ = 4 := by norm_num [count_eq hard_counts]
  refine ⟨hv,?_,?_,⟨7,Iic 1,rfl,.inr ⟨1,rfl,rfl⟩,by decide,rfl⟩,by unfold Covers; decide,
    ?_,?_,?_,core_strict hard_ends.last hv.ge (fun _ hs hc _ => hard_no_master hs hc)⟩
  all_goals norm_num [count_eq hp,count_eq ht,count_eq hard_counts,count_eq inside_counts]

end Control

end
end Msverify.K3.Q1.Earlier
