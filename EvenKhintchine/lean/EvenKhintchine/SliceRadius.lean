import EvenKhintchine.SlicePower

noncomputable section
namespace EK.Slice
open Set Real

variable {q t x s : ℝ}

private theorem descent {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (df : ∀ u ∈ Icc a b, HasDerivAt f (g u) u) (dg : ∀ u ∈ Ioo a b, g u ≤ 0) :
    f b ≤ f a := by
  have h : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun z hz => (df z hz).continuousAt.continuousWithinAt)
      (fun z hz => (df z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(df z (interior_subset hz)).deriv]
    rw [interior_Icc] at hz
    exact dg z hz
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

def sym (f : ℝ → ℝ) (x : ℝ) := (f x+f (-x))/2
def skew (f : ℝ → ℝ) (x : ℝ) := (f x-f (-x))/2

private theorem parity {f g : ℝ → ℝ} (h : HasDerivAt f (g x) x) (k : HasDerivAt f (g (-x)) (-x)) :
    HasDerivAt (sym f) (skew g x) x ∧ HasDerivAt (skew f) (sym g x) x := by
  have hh := k.comp x (hasDerivAt_id' x).neg
  constructor
  · convert! (h.add hh).div_const 2 using 1
    unfold skew;ring
  · convert! (h.sub hh).div_const 2 using 1
    unfold sym;ring

variable (r : Jet (1/1))

theorem radial_second (h : ∀ z ∈ Ioo (0:ℝ) 1, skew r.i z ≤ 0)
    (hx : x ∈ Ioo (0:ℝ) 1) : x*sym r.h x-skew r.g x ≤ 0 := by
  have hd (z) (hz : z ∈ Icc (0:ℝ) x) :
      HasDerivAt (fun u => u*sym r.h u-skew r.g u) (z*skew r.i z) z := by
    have ha := parity (g:=r.i) (r.dh z (by linarith [hz.2,hx.2]))
      (r.dh (-z) (by linarith [hz.1]))
    have hb := parity (g:=r.h) (r.dg z (by linarith [hz.2,hx.2]))
      (r.dg (-z) (by linarith [hz.1]))
    convert! ((hasDerivAt_id' z).mul ha.1).sub hb.2 using 1
    ring
  have he := descent (g:=fun z => z*skew r.i z) hx.1.le hd (fun z hz =>
    mul_nonpos_of_nonneg_of_nonpos hz.1.le (h z ⟨hz.1,hz.2.trans hx.2⟩))
  simpa [skew] using he

theorem radial_aux (h : ∀ z ∈ Ioo (0:ℝ) 1, skew r.j z ≤ 0)
    (hx : x ∈ Ioo (0:ℝ) 1) : x*sym r.i x-skew r.h x ≤ 0 := by
  have hd (z) (hz : z ∈ Icc (0:ℝ) x) :
      HasDerivAt (fun u => u*sym r.i u-skew r.h u) (z*skew r.j z) z := by
    have ha := parity (g:=r.j) (r.di z (by linarith [hz.2,hx.2]))
      (r.di (-z) (by linarith [hz.1]))
    have hb := parity (g:=r.i) (r.dh z (by linarith [hz.2,hx.2]))
      (r.dh (-z) (by linarith [hz.1]))
    convert! ((hasDerivAt_id' z).mul ha.1).sub hb.2 using 1
    ring
  have he := descent (g:=fun z => z*skew r.j z) hx.1.le hd (fun z hz =>
    mul_nonpos_of_nonneg_of_nonpos hz.1.le (h z ⟨hz.1,hz.2.trans hx.2⟩))
  simpa [skew] using he

theorem radial_third (h : ∀ z ∈ Ioo (0:ℝ) 1, skew r.j z ≤ 0)
    (hx : x ∈ Ioo (0:ℝ) 1) : x^2*skew r.h x-3*x*sym r.g x+3*skew r.f x ≤ 0 := by
  have hd (z) (hz : z ∈ Icc (0:ℝ) x) :
      HasDerivAt (fun u => u^2*skew r.h u-3*u*sym r.g u+3*skew r.f u)
        (z*(z*sym r.i z-skew r.h z)) z := by
    have ha := parity (g:=r.i) (r.dh z (by linarith [hz.2,hx.2]))
      (r.dh (-z) (by linarith [hz.1]))
    have hb := parity (g:=r.h) (r.dg z (by linarith [hz.2,hx.2]))
      (r.dg (-z) (by linarith [hz.1]))
    have hc := parity (g:=r.g) (r.df z (by linarith [hz.2,hx.2]))
      (r.df (-z) (by linarith [hz.1]))
    have dz := hasDerivAt_id' z
    convert! ((((dz.pow 2).mul ha.2).sub ((dz.const_mul 3).mul hb.1)).add
      (hc.2.const_mul 3)) using 1
    simp only [Pi.pow_apply];ring
  have he := descent (g:=fun z => z*(z*sym r.i z-skew r.h z)) hx.1.le hd (fun z hz =>
    mul_nonpos_of_nonneg_of_nonpos hz.1.le (radial_aux r h ⟨hz.1,hz.2.trans hx.2⟩))
  simpa [skew] using he

def radial (t s : ℝ) := sym r.f s+t*skew r.f s/s+
  (s*skew r.g s+t*(s*sym r.g s-skew r.f s)/s)*(t^2-s^2)/(2*s^2)

def radialD (t s : ℝ) := (t^2-s^2)*
  ((s*sym r.h s-skew r.g s)/(2*s^2)+
  t*(s^2*skew r.h s-3*s*sym r.g s+3*skew r.f s)/(2*s^4))

set_option maxHeartbeats 900000 in
theorem radial_deriv (hs : 0 < s) (hv : s ≤ 1) (t : ℝ) :
    HasDerivAt (radial r t) (radialD r t s) s := by
  have hb := parity (g:=r.h) (r.dg s (by linarith)) (r.dg (-s) (by linarith))
  have hc := parity (g:=r.g) (r.df s (by linarith)) (r.df (-s) (by linarith))
  have d := hasDerivAt_id' s
  convert! (hc.1.add ((hc.2.const_mul t).div d hs.ne')).add
    (((((d.mul hb.2).add ((((d.mul hb.1).sub hc.2).const_mul t).div d hs.ne')).mul
      ((d.pow 2).const_sub (t^2)))).div ((d.pow 2).const_mul 2) (by simp only [Pi.pow_apply];positivity)) using 1
  simp only [Pi.pow_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,radialD]
  field_simp
  ring

theorem radial_mono (h : ∀ z ∈ Ioo (0:ℝ) 1, skew r.i z ≤ 0)
    (g : ∀ z ∈ Ioo (0:ℝ) 1, skew r.j z ≤ 0)
    (hs : 0 < s) (hv : s ≤ 1) (ht : 1 ≤ t) : radial r t 1 ≤ radial r t s := by
  apply descent (g:=radialD r t) hv (fun z hz => radial_deriv r (hs.trans_le hz.1) hz.2 t)
  intro z hz
  have h0 := hs.trans hz.1
  have h1 : z ∈ Ioo (0:ℝ) 1 := ⟨h0,hz.2⟩
  have h2 : 0 ≤ t := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (pow_le_pow_left₀ h0.le (hz.2.le.trans ht) _))
    (add_nonpos (div_nonpos_of_nonpos_of_nonneg (radial_second r h h1) (by positivity))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos h2 (radial_third r g h1)) (by positivity)))



theorem radial_curve (hq : 0 < q) (hs : 0 < s) (y : ℝ) :
    radial (curve hq zero_lt_one) (s*y) s = (curve hq hs).herm y := by
  simp only [radial,sym,skew,Jet.herm,Jet.first,Jet.second,Jet.thirdCoeff,Jet.mean,curve,
    basis,mul_one,one_mul,mul_neg]
  field_simp
  ring

theorem curve_mono (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    {y : ℝ} (ht : 1 ≤ s*y) :
    (curve hq zero_lt_one).herm (s*y) ≤ (curve hq hs).herm y := by
  rw [← radial_curve hq hs,← radial_curve hq zero_lt_one,one_mul]
  refine radial_mono _ ?_ ?_ hs hv ht
  · intro z hz
    have h := rpow_le_rpow_of_nonpos (show 0 < 1-z by linarith [hz.2])
      (show 1-z ≤ 1- -z by linarith [hz.1]) (show q-1 ≤ 0 by linarith)
    have ha := factor_pos hq
    simp only [skew,curve,one_mul,one_pow,mul_one]
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  · intro z hz
    have h := rpow_le_rpow_of_nonpos (show 0 < 1-z by linarith [hz.2])
      (show 1-z ≤ 1- -z by linarith [hz.1]) (show q-2 ≤ 0 by linarith)
    simp only [skew,curve,one_mul,one_pow,mul_one]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (factor_pos hq).le (sub_nonneg.mpr hu))]

end EK.Slice
