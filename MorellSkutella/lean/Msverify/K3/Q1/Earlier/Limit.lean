/-
Q1-13c. T1 can succeed when every single-window choice fails.
The pure-B comparison is about the literal multipliers.
-/
import Msverify.K3.Q1.Earlier.Failures
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


theorem low_best (p : Parameters) (x : Letter) (h : Bool) :
    price p x false (B x) ≤ price p x false h := by
  have hp := p.beta_pos
  cases h <;> cases x <;>
    simp [price,wt,A,B,t,out,d,D,max_eq_left p.beta_nonneg] <;> nlinarith

def best (p : Parameters) (x : Letter) (h : Bool) :=
  price p x h (if h then mode true x else B x)

theorem best_le (p : Parameters) (x : Letter) (h m : Bool) :
    best p x h ≤ price p x h m := by
  cases h
  · exact low_best p x m
  exact best_mode p x m

theorem window_lower (s : Finset (Fin n)) (h : Bool) (m : Fin n → Bool) :
    D p + wt p h + ∑ i ∈ s, best p (w i) h ≤ (window p w s h m).rhs := by
  rw [window_rhs]
  apply add_le_add le_rfl
  exact sum_le_sum fun _ _ => best_le ..

/-- Conservation on the pure-B word has smaller fixed price than
any literal normalized window. Scaling its multipliers by d does
reproduce the all-high whole-window inequality in this special case. -/
theorem t3_fixed (p : Parameters) (w : Fin n → Letter) (s : Finset (Fin n))
    (h : Bool) (m : Fin n → Bool) :
    (t3 p w).fixed < (window p w s h m).fixed := by
  have hd := d_pos p
  have hp : 0 < D p := by unfold D; linarith [p.alpha_pos,p.beta_pos]
  have h1 : 1 < d p := by unfold d; linarith [p.beta_pos]
  have h2 : 1 ≤ wt p h := by cases h <;> simp [wt,h1.le]
  have h3 : D p/d p < D p := by
    rw [div_lt_iff₀ hd]
    nlinarith
  simp [t3,window,slots,frame,plus]
  rw [mul_comm (d p)⁻¹,← div_eq_mul_inv]
  linarith

namespace Control

def pairOfFerries : Fin 2 → Letter := ![b2,b2]

theorem pure_comparison (p : Parameters) :
    Rows p pairOfFerries (t3 p pairOfFerries) ∧ (t3 p pairOfFerries).pass ∧
    Rows p pairOfFerries (allHigh p pairOfFerries univ) ∧
    (allHigh p pairOfFerries univ).pass ∧
    d p * (t3 p pairOfFerries).rhs = (allHigh p pairOfFerries univ).rhs := by
  have ht : totals pairOfFerries univ = (0,0,4,0,0,0) := by decide
  have hs : Span pairOfFerries univ := ⟨1,∅,rfl,.inl rfl,by decide,by decide⟩
  obtain ⟨hr,hp,hv,_⟩ := pure_B p (w := pairOfFerries) (by decide)
    (by norm_num [count_eq ht])
  refine ⟨hr,hp,window_rows hs _ _,no_anchors ?_ ?_,?_⟩
  · norm_num [count_eq ht]
  · norm_num [count_eq ht]
  rw [hv,high_rhs]
  norm_num [count_eq ht]
  have hd := d_pos p
  field_simp
  ring

def alternation : Fin 6 → Letter := ![a3,mid,b1,b1,mid,a3]

theorem alternation_thread (p : Parameters) :
    bal alternation univ = 4 ∧ alternation 1 = mid ∧ Ends alternation 5 1 2 3 ∧
    Rows p alternation (t1 p alternation 5 1 2 3) ∧ (t1 p alternation 5 1 2 3).pass := by
  have h : Ends alternation 5 1 2 3 := by
    constructor <;> first | decide | unfold LastEntry; decide
  have hw : totals alternation univ = (2,6,2,2,2,2) := by decide
  have hi : Ioo (2 : Fin 6) 3 = ∅ := by decide
  have hv : bal alternation univ = 4 := by norm_num [count_eq hw]
  refine ⟨hv,rfl,h,t1_rows h,t1_extremal h ?_ ?_ hv ?_ ?_⟩
  · unfold C1; decide
  · unfold C3; decide
  · norm_num [count_eq hw]
  rw [hi]
  have hz : totals alternation ∅ = (0,0,0,0,0,0) := by decide
  norm_num [count_eq hw,count_eq hz]

def Cases (s : Finset (Fin 6)) :=
  totals alternation s ∈ [(1,3,0,0,0,1),(1,3,1,1,1,1),(1,3,2,1,1,1),
    (2,6,2,2,2,2),(0,0,1,0,0,0),(0,0,2,0,0,0)]

theorem cases_list {s} (hs : Span alternation s) : Cases s := by
  obtain ⟨b,r,hb,hr,hsub,rfl⟩ := hs
  rcases hr with rfl | ⟨e,he,rfl⟩
  · exact (show ∀ j, out (alternation j) = false → Cases (Iic j \ ∅) by unfold Cases; decide) b hb
  exact (show ∀ i j, out (alternation i) = true → out (alternation j) = false →
    Iic i ⊆ Iic j → Cases (Iic j \ Iic i) by unfold Cases; decide) e b he hb hsub

def a3price (p : Parameters) (h : Bool) :=
  3+p.alpha+(if h then p.beta*(1-p.beta) else 0)

theorem alternation_prices (p : Parameters) (h : Bool) (i : Fin 6) :
    best p (alternation i) h =
      -(a3price p h)*(n3 (alternation i) : ℝ) - wt p h*(tf (alternation i) : ℝ) +
      (1+p.beta+wt p h)*(km (alternation i) : ℝ) := by
  have hletters : ∀ j, alternation j = a3 ∨ alternation j = b1 ∨ alternation j = mid := by decide
  rcases hletters i with he | he | he <;> rw [he] <;> cases h <;>
    simp [best,a3price,mode,price,wt,n3,tf,km,t,bit,A,B,out,d,D,
      max_eq_left p.beta_nonneg] <;> ring

theorem alternation_sum (p : Parameters) (s : Finset (Fin 6)) (h : Bool) :
    ∑ i ∈ s, best p (alternation i) h =
      -(a3price p h)*cnt alternation s n3 - wt p h*cnt alternation s tf +
      (1+p.beta+wt p h)*cnt alternation s km := by
  simp only [alternation_prices,sum_add_distrib,sum_sub_distrib,← mul_sum,cnt]

/-- All windows, both frames and all independent entry modes.
At equality b=1/2 a zero RHS still fails the historical test. -/
theorem alternation_no_window (p : Parameters) (ha : p.alpha = p.beta) (hb : 1/2 ≤ p.beta)
    (s : Finset (Fin 6)) (hs : Span alternation s) (h : Bool) (m : Fin 6 → Bool) :
    ¬ (window p alternation s h m).pass := by
  intro hpass
  have hneg := lt_of_le_of_lt (window_lower s h m) hpass.2
  rw [alternation_sum] at hneg
  have hx := cases_list hs
  simp only [Cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  have hp := p.beta_lt_one
  rcases hx with he | he | he | he | he | he <;> cases h <;>
    norm_num [count_eq he,a3price,wt,d,D,ha] at hneg <;> nlinarith

end Control

end
end Msverify.K3.Q1.Earlier
