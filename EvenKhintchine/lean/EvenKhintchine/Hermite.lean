import EvenKhintchine.FiveScalar
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Hermite interpolation at two double nodes and a right endpoint. -/
noncomputable section
namespace EK.Five
open Real Set
variable {f g h i j k : ℝ → ℝ} {u v w y z : ℝ}

def D (f g : ℝ → ℝ) : Prop := ∀ x, 0 < x → HasDerivAt f (g x) x

theorem D.between (hd : D f g) (hu : 0 < u) (hv : u < v) (hf : f u = 0) (hg : f v = 0) :
    ∃ x ∈ Ioo u v, g x = 0 :=
  exists_hasDerivAt_eq_zero hv (fun x hx => (hd x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (hf.trans hg.symm) (fun x hx => hd x (hu.trans hx.1))

theorem D.five (df : D f g) (dg : D g h) (dh : D h i) (di : D i j)
    (hu : 0 < u) (hv : u < v) (hw : v < w) (hy : w < y) (hz : y < z)
    (fu : f u = 0) (fv : f v = 0) (fw : f w = 0) (fy : f y = 0) (fz : f z = 0) :
    ∃ x, 0 < x ∧ j x = 0 := by
  obtain ⟨a,ha,fa⟩ := df.between hu hv fu fv
  obtain ⟨b,hb,fb⟩ := df.between (hu.trans hv) hw fv fw
  obtain ⟨c,hc,fc⟩ := df.between (hu.trans (hv.trans hw)) hy fw fy
  obtain ⟨d,hd,fd⟩ := df.between (hu.trans (hv.trans (hw.trans hy))) hz fy fz
  have h1 := hu.trans ha.1
  have h2 := ha.2.trans hb.1
  have h3 := hb.2.trans hc.1
  obtain ⟨r,hr,fr⟩ := dg.between h1 h2 fa fb
  obtain ⟨s,hs,fs⟩ := dg.between (h1.trans h2) h3 fb fc
  obtain ⟨t,ht,ft⟩ := dg.between (h1.trans (h2.trans h3)) (hc.2.trans hd.1) fc fd
  obtain ⟨l,hl,fl⟩ := dh.between (h1.trans hr.1) (hr.2.trans hs.1) fr fs
  obtain ⟨m,hm,fm⟩ := dh.between ((h1.trans h2).trans hs.1) (hs.2.trans ht.1) fs ft
  obtain ⟨x,hx,fx⟩ := di.between ((h1.trans hr.1).trans hl.1) (hl.2.trans hm.1) fl fm
  exact ⟨x,(((h1.trans hr.1).trans hl.1).trans hx.1),fx⟩

theorem D.hermite (df : D f g) (dg : D g h) (dh : D h i) (di : D i j) (dj : D j k)
    (f1 : f 1 = 0) (f2 : f 2 = 0) (f4 : f 4 = 0) (g1 : g 1 = 0) (g2 : g 2 = 0)
    (hu : 0 < u) (hv : u < 4) (h1 : u ≠ 1) (h2 : u ≠ 2) (fu : f u = 0) :
    ∃ x, 0 < x ∧ k x = 0 := by
  rcases lt_or_gt_of_ne h1 with h|h
  · obtain ⟨a,ha,fa⟩ := df.between hu h fu f1
    obtain ⟨b,hb,fb⟩ := df.between zero_lt_one (by norm_num : (1:ℝ) < 2) f1 f2
    obtain ⟨c,hc,fc⟩ := df.between (by norm_num) (by norm_num : (2:ℝ) < 4) f2 f4
    exact dg.five dh di dj (hu.trans ha.1) ha.2 hb.1 hb.2 hc.1 fa g1 fb g2 fc
  rcases lt_or_gt_of_ne h2 with h'|h'
  · obtain ⟨a,ha,fa⟩ := df.between zero_lt_one h f1 fu
    obtain ⟨b,hb,fb⟩ := df.between hu h' fu f2
    obtain ⟨c,hc,fc⟩ := df.between (by norm_num) (by norm_num : (2:ℝ) < 4) f2 f4
    exact dg.five dh di dj zero_lt_one ha.1 (ha.2.trans hb.1) hb.2 hc.1 g1 fa fb g2 fc
  · obtain ⟨a,ha,fa⟩ := df.between zero_lt_one (by norm_num : (1:ℝ) < 2) f1 f2
    obtain ⟨b,hb,fb⟩ := df.between (by norm_num) h' f2 fu
    obtain ⟨c,hc,fc⟩ := df.between hu hv fu f4
    exact dg.five dh di dj zero_lt_one ha.1 ha.2 hb.1 (hb.2.trans hc.1) g1 fa g2 fb fc

def poly (A B C L E F x : ℝ) := A+B*x+C*x^2+L*x^3+E*x^4+F*x^5

def err (A B C L E F d w x : ℝ) := poly A B C L E F x - w*x^d

theorem err_D (A B C L E F d w : ℝ) :
    D (err A B C L E F d w) (err B (2*C) (3*L) (4*E) (5*F) 0 (d-1) (w*d)) := by
  intro x hx
  have h := hasDerivAt_id' x
  have hh := ((((((h.const_mul B).const_add A).add ((h.pow 2).const_mul C)).add
    ((h.pow 3).const_mul L)).add ((h.pow 4).const_mul E)).add ((h.pow 5).const_mul F)).sub
      ((h.rpow_const (p:=d) (.inl hx.ne')).const_mul w)
  unfold err poly
  convert! hh using 1
  norm_num;ring

end EK.Five
