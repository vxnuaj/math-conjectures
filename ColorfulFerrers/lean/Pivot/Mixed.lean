import Pivot.Cycle
import Pivot.Switch

/-!
For a cycle, divide the two refresh probabilities at positions 5 and 6
by those at positions 3 and 8. The resulting ratio averages at least
one over cycles, by cancellation of logarithms under cyclic rotation.
For the upper bound, integrate first over the two hidden labels 3 and 8.
-/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

namespace Mixing

variable {X Y Z : Type} [Fintype X] [Fintype Z]

/-- The probability of preserving the cycle upon refreshing the X label of q. -/
def refreshX (x : Dist X) (P : Arr X Y Z) (p q r : Cell X Y Z) : ℝ :=
  x.mass fun a => Nine P p (a,q.2) r

/-- The corresponding probability for the Z label of q. -/
def refreshZ (z : Dist Z) (P : Arr X Y Z) (p q r : Cell X Y Z) : ℝ :=
  z.mass fun c => Nine P p (q.1,q.2.1,c) r

variable (x : Dist X) (z : Dist Z) (P : Arr X Y Z)

omit [Fintype Z] in
theorem nextX (p q r : Cell X Y Z) :
    refreshX x P q r p = x.mass fun a => Nine P p q (a,r.2) := by
  unfold refreshX
  congr 1
  funext a
  exact propext ⟨fun h => cycle_next (cycle_next h),cycle_next⟩

omit [Fintype X] in
theorem nextZ (p q r : Cell X Y Z) :
    refreshZ z P q r p = z.mass fun c => Nine P p q (r.1,r.2.1,c) := by
  unfold refreshZ
  congr 1
  funext c
  exact propext ⟨fun h => cycle_next (cycle_next h),cycle_next⟩

def ratio (p q r : Cell X Y Z) : ℝ :=
  if Nine P p q r then
    (refreshZ z P p q r * refreshX x P q r p) /
      (refreshX x P p q r * refreshZ z P q r p)
  else 0

def drift (p q r : Cell X Y Z) : ℝ :=
  if Nine P p q r then Real.log (refreshZ z P p q r) - Real.log (refreshX x P p q r)
  else 0

/-- For a cycle the logarithm of the ratio is the difference between
the two drift terms. Apply log t ≤ t - 1. All terms vanish off cycles. -/
theorem ratio_pointwise (hx : ∀ a, 0 < x.p a) (hz : ∀ c, 0 < z.p c)
    (p q r : Cell X Y Z) :
    (if Nine P p q r then (1 : ℝ) else 0) + drift x z P p q r ≤
      ratio x z P p q r + drift x z P q r p := by
  unfold ratio drift
  by_cases h : Nine P p q r
  · rw [if_pos h,if_pos h,if_pos h,if_pos (cycle_next h)]
    have a : 0 < refreshX x P p q r := (hx q.1).trans_le (x.atom_le h)
    have b : 0 < refreshZ z P p q r := (hz q.2.2).trans_le (z.atom_le h)
    have c : 0 < refreshX x P q r p := (hx r.1).trans_le (x.atom_le (cycle_next h))
    have d : 0 < refreshZ z P q r p := (hz r.2.2).trans_le (z.atom_le (cycle_next h))
    have m := Real.log_le_sub_one_of_pos (div_pos (mul_pos b c) (mul_pos a d))
    rw [Real.log_div (mul_pos b c).ne' (mul_pos a d).ne',
      Real.log_mul b.ne' c.ne',Real.log_mul a.ne' d.ne'] at m
    linarith only [m]
  · have k : ¬Nine P q r p := fun g => h (cycle_next (cycle_next g))
    simp only [if_neg h,if_neg k,le_refl]

variable {A : Type} [Fintype A]
def mean (w : Dist A) (f : A → A → A → ℝ) : ℝ :=
  w.avg fun p => w.avg fun q => w.avg (f p q)

theorem mean_add (w : Dist A) (f g : A → A → A → ℝ) :
    mean w (fun p q r => f p q r + g p q r) = mean w f + mean w g := by
  simp only [mean,Dist.add]

theorem mean_rotate (w : Dist A) (f : A → A → A → ℝ) :
    mean w (fun p q r => f q r p) = mean w f := by
  unfold mean
  rw [w.swap w]
  exact w.congr fun q => w.swap w _

theorem ratio_lower [Fintype Y] (hx : ∀ a, 0 < x.p a) (hz : ∀ c, 0 < z.p c)
    (w : Dist (Cell X Y Z)) : cycles w P ≤ mean w (ratio x z P) := by
  have h : mean w (fun p q r => (if Nine P p q r then 1 else 0) + drift x z P p q r) ≤
      mean w (fun p q r => ratio x z P p q r + drift x z P q r p) :=
    w.mono fun p => w.mono fun q => w.mono (ratio_pointwise x z P hx hz p q)
  rw [mean_add,mean_add,mean_rotate w (drift x z P)] at h
  exact le_of_add_le_add_right h

/-- On each nonempty fiber the denominator is constant and equals its mass. -/
theorem normalize (w : Dist A) (R : A → Prop) (f d : A → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hf : ∀ t, R t → f t ≤ b) (hd : ∀ t, R t → d t = w.mass R) :
    w.avg (fun t => if R t then f t / d t else 0) ≤ b := by
  calc
    _ ≤ w.avg (fun t => if R t then b / w.mass R else 0) := by
      apply w.mono
      intro t
      by_cases h : R t
      · rw [if_pos h,if_pos h,hd t h]
        exact div_le_div_of_nonneg_right (hf t h) (w.mass_nn R)
      · rw [if_neg h,if_neg h]
    _ = b / w.mass R * w.mass R := w.scale _ _
    _ ≤ b := by
      rcases (w.mass_nn R).eq_or_lt with h|h
      · rw [← h,mul_zero]
        exact hb
      · exact (div_mul_cancel₀ b h.ne').le

variable (p : Cell X Y Z) (v : Y × Z) (u : X × Y)

/-- The four visible labels outside p are v and u. The pair t contains
the two remaining labels, at positions 3 and 8. -/
def completion (t : X × Z) : Prop := Nine P p (t.1,v) (u.1,u.2,t.2)

/-- Put the first new label in the second opponent, the second in the first. -/
def output (s : X × Z) : Prop :=
  Four P p (u.1,v.1,s.2) ∧ Five P p (s.1,u.2,v.2)

/-- Switching between a fixed completion and any other one shows that the
two hidden labels can be varied independently. Their individual refresh
probabilities therefore multiply to the full mass of completions. -/
theorem denominator (hg : Good P) (t : X × Z) (ht : completion P p v u t) :
    refreshX x P p (t.1,v) (u.1,u.2,t.2) * refreshZ z P (t.1,v) (u.1,u.2,t.2) p =
      (x.times z).mass (completion P p v u) := by
  have e : completion P p v u = fun s =>
      Nine P p (s.1,v) (u.1,u.2,t.2) ∧ Nine P p (t.1,v) (u.1,u.2,s.2) := by
    funext s
    apply propext
    constructor
    · intro hs
      exact ⟨switch_nine (q := (t.1,v)) (r := (u.1,u.2,s.2)) hg hs ht,
        switch_nine (q := (s.1,v)) (r := (u.1,u.2,t.2)) hg ht hs⟩
    · rintro ⟨h,k⟩
      exact switch_nine (q := (t.1,v)) (r := (u.1,u.2,t.2)) hg h k
  rw [nextZ,e,refreshX,← x.rectangle z]

/-- Two successful refreshes give separate witnesses for the two classes.
The witnesses need no joint realization on one cycle. -/
theorem numerator (t : X × Z) :
    refreshZ z P p (t.1,v) (u.1,u.2,t.2) * refreshX x P (t.1,v) (u.1,u.2,t.2) p ≤
      (x.times z).mass (output P p v u) := by
  rw [nextX,refreshZ,mul_comm,← x.rectangle z]
  exact (x.times z).mass_mono fun s hs =>
    ⟨⟨(t.1,u.2,t.2),hs.2⟩,⟨(t.1,v.1,t.2),hs.1⟩⟩

theorem fiber_bound (hg : Good P) :
    (x.times z).avg (fun t => ratio x z P p (t.1,v) (u.1,u.2,t.2)) ≤
      (x.times z).mass (output P p v u) :=
  normalize (x.times z) (completion P p v u)
    (fun t => refreshZ z P p (t.1,v) (u.1,u.2,t.2) * refreshX x P (t.1,v) (u.1,u.2,t.2) p)
    (fun t => refreshX x P p (t.1,v) (u.1,u.2,t.2) * refreshZ z P (t.1,v) (u.1,u.2,t.2) p)
    _ ((x.times z).mass_nn _) (fun t _ => numerator x z P p v u t)
    (denominator x z P p v u hg)

variable [Fintype Y] (y : Dist Y)

/-- Expose the four visible labels, then the two hidden ones. -/
theorem split_input (f : Cell X Y Z → Cell X Y Z → ℝ) :
    (law x y z).avg (fun q => (law x y z).avg (f q)) =
      ((y.times z).times (x.times y)).avg fun s =>
        (x.times z).avg fun t => f (t.1,s.1) (s.2.1,s.2.2,t.2) := by
  let e : (Cell X Y Z × Cell X Y Z) ≃ ((Y × Z) × X × Y) × X × Z :=
    ⟨fun a => ((a.1.2,a.2.1,a.2.2.1),a.1.1,a.2.2.2),
     fun a => ((a.2.1,a.1.1),a.1.2.1,a.1.2.2,a.2.2),fun _ => rfl,fun _ => rfl⟩
  let w := law x y z
  let l := (y.times z).times (x.times y)
  calc
    _ = (w.times w).avg (fun a => f a.1 a.2) := (w.times_avg w _).symm
    _ = (l.times (x.times z)).avg (fun a =>
          f (a.2.1,a.1.1) (a.1.2.1,a.1.2.2,a.2.2)) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro a
      simp only [e,w,l,law,times,Equiv.coe_fn_mk]
      ac_rfl
    _ = _ := l.times_avg (x.times z) _

/-- The same law after the two separate refreshes, ordered as opponents. -/
theorem split_output :
    (law x y z).mass (Four P p) * (law x y z).mass (Five P p) =
      ((y.times z).times (x.times y)).avg fun s => (x.times z).mass (output P p s.1 s.2) := by
  let e : (Cell X Y Z × Cell X Y Z) ≃ ((Y × Z) × X × Y) × X × Z :=
    ⟨fun a => (((a.1.2.1,a.2.2.2),a.1.1,a.2.2.1),a.2.1,a.1.2.2),
     fun a => ((a.1.2.1,a.1.1.1,a.2.2),a.2.1,a.1.2.2,a.1.1.2),fun _ => rfl,fun _ => rfl⟩
  let l := (y.times z).times (x.times y)
  rw [← Dist.rectangle]
  calc
    _ = (l.times (x.times z)).mass (fun a => output P p a.1.1 a.1.2 a.2) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro a
      simp only [e,l,law,times,Equiv.coe_fn_mk,output]
      ac_rfl
    _ = _ := l.times_mass (x.times z) _

theorem ratio_upper (hg : Good P) : mean (law x y z) (ratio x z P) ≤ mixed (law x y z) P := by
  apply (law x y z).mono
  intro a
  rw [split_input,split_output]
  exact Dist.mono _ fun s => fiber_bound x z P a s.1 s.2 hg

end Mixing

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
/-- The mixed product at the first orientation already bounds the cycle
probability. Positivity along Y is redundant for this orientation. -/
theorem mixed_bound (x : Dist X) (y : Dist Y) (z : Dist Z)
    (hx : ∀ a, 0 < x.p a) (_hy : ∀ a, 0 < y.p a) (hz : ∀ a, 0 < z.p a)
    (P : Arr X Y Z) (hg : Good P) : cycles (law x y z) P ≤ mixed (law x y z) P :=
  (Mixing.ratio_lower x z P hx hz _).trans (Mixing.ratio_upper x z P y hg)

end Ferrers.Stab.Pivot
