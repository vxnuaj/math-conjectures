import EvenKhintchine.StripPower

noncomputable section
namespace EK.Strip
open Real Set
variable {p y s t : ℝ}

def factor (p : ℝ) := p*(p-1)/6
def remainder (p y z : ℝ) :=
  sym p y z - factor p * sym 3 y z - (p*(p-1)*shift (p-2) y)/2 * z^2
def first (p y z : ℝ) :=
  sym' p y z - factor p * sym' 3 y z - p*(p-1)*shift (p-2) y * z
def second (p y z : ℝ) :=
  p*(p-1)*(sym (p-2) y z - sym 1 y z - shift (p-2) y)
def fee (p y : ℝ) := p*(p-1)*(3-p)*kernel y/2
def gain (p y s t : ℝ) := sym p y 1 + sym p y 0 - sym p y s - sym p y t

theorem factor_pos (hp : 2 < p) : 0 < factor p := by
  have : 0 < p-1 := by linarith
  unfold factor;positivity

private theorem twice {f g : ℝ → ℝ}
    (hg : g 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x)
    (hd' : ∀ x ∈ Icc (0:ℝ) 1, ∃ u, 0 ≤ u ∧ HasDerivAt g u x) : MonotoneOn f (Icc 0 1) := by
  have hm : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun x hx => (hd' x hx).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun x hx => (hd' x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨u,hu,hd''⟩ := hd' x (interior_subset hx)
      rwa [hd''.deriv]
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x).deriv]
    exact hg.symm.le.trans (hm (by norm_num) (interior_subset hx) (interior_subset hx).1)

theorem rem_deriv (hp : 2 < p) (y z : ℝ) : HasDerivAt (remainder p y) (first p y z) z := by
  have hd := (sym_deriv hp y z).sub ((sym_deriv (by norm_num : (2:ℝ)<3) y z).const_mul (factor p))
  convert! hd.sub (((hasDerivAt_id' z).pow 2).const_mul (p*(p-1)*shift (p-2) y/2)) using 1
  unfold first;ring

theorem first_deriv (hp : 2 < p) (y z : ℝ) : HasDerivAt (first p y) (second p y z) z := by
  have hd := (sym_second hp y z).sub ((sym_second (by norm_num : (2:ℝ)<3) y z).const_mul (factor p))
  convert! hd.sub ((hasDerivAt_id' z).const_mul (p*(p-1)*shift (p-2) y)) using 1
  unfold second factor;rw [show (3:ℝ)-2=1 by norm_num];ring

theorem fee_bound (hp : 2 < p) (hu : p ≤ 3) (hy : 0 ≤ y) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |second p y z| ≤ 2*fee p y := by
  have h : 0 < p*(p-1) := by nlinarith
  rw [second,abs_mul,abs_of_pos h,fee]
  linarith only [mul_le_mul_of_nonneg_left
    (uniform_power (sub_pos.mpr hp) (by linarith) hy hz) h.le]

theorem rem_bounds (hp : 2 < p) (hu : p ≤ 3) (hy : 0 ≤ y) :
    MonotoneOn (fun z => fee p y*z^2+remainder p y z) (Icc (0:ℝ) 1) ∧
    MonotoneOn (fun z => fee p y*z^2-remainder p y z) (Icc (0:ℝ) 1) := by
  have h : first p y 0 = 0 := by simp [first,sym']
  have h1 (z : ℝ) : HasDerivAt (fun t => fee p y*t^2) (2*fee p y*z) z := by
    convert! ((hasDerivAt_id' z).pow 2).const_mul (fee p y) using 1
    ring
  have h2 (z : ℝ) : HasDerivAt (fun t => 2*fee p y*t) (2*fee p y) z := by
    simpa using (hasDerivAt_id' z).const_mul (2*fee p y)
  constructor
  · refine twice (g:=fun z => 2*fee p y*z+first p y z) (by simp [h])
      (fun x => (h1 x).add (rem_deriv hp y x)) (fun x hx => ⟨_,?_,(h2 x).add (first_deriv hp y x)⟩)
    linarith only [(abs_le.mp (fee_bound hp hu hy hx)).1]
  · refine twice (g:=fun z => 2*fee p y*z-first p y z) (by simp [h])
      (fun x => (h1 x).sub (rem_deriv hp y x)) (fun x hx => ⟨_,?_,(h2 x).sub (first_deriv hp y x)⟩)
    linarith only [(abs_le.mp (fee_bound hp hu hy hx)).2]

theorem gain_error (hp : 2 < p) (hu : p ≤ 3) (hy : 0 ≤ y)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (he : s^2+t^2=1) :
    factor p * gain 3 y s t - 2*fee p y*t^2 ≤ gain p y s t := by
  obtain ⟨h1,h2⟩ := rem_bounds hp hu hy
  have hh := h1 hs (by norm_num) hs.2
  have hk := h2 (by norm_num) ht ht.1
  unfold remainder at hh hk
  unfold gain
  linarith only [hh,hk,congrArg (fun z => p*(p-1)*shift (p-2) y*z) he,
    congrArg (fun z => fee p y*z) he]
end EK.Strip
