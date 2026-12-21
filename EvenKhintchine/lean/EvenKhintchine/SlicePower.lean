import EvenKhintchine.SliceInterp

noncomputable section
namespace EK.Slice
open Real Set

def factor (q : ℝ) := (q+2)*(q+1)*q/24

variable {q s x y : ℝ}

theorem factor_pos (hq : 0 < q) : 0 < factor q := by unfold factor;positivity

theorem base_pos (hs : 0 < s) (hx : x < 1/s) : 0 < 1-s*x := by
  rw [mul_comm]
  exact sub_pos.mpr ((lt_div_iff₀ hs).mp hx)

theorem base_le (hs : 0 < s) (hx : x ≤ 1/s) : 0 ≤ 1-s*x := by
  rw [mul_comm]
  exact sub_nonneg.mpr ((le_div_iff₀ hs).mp hx)

def curve (hq : 0 < q) (hs : 0 < s) : Jet (1/s) where
  f x := (1-s*x)^(q+2)
  g x := -s*(q+2)*(1-s*x)^(q+1)
  h x := s^2*(q+2)*(q+1)*(1-s*x)^q
  i x := -24*factor q*s^3*(1-s*x)^(q-1)
  j x := -24*factor q*(1-q)*s^4*(1-s*x)^(q-2)
  df t _ := by
    convert! (((hasDerivAt_id' t).const_mul s).const_sub 1).rpow_const
      (.inr (by linarith : 1 ≤ q+2)) using 1
    rw [show q+2-1=q+1 by ring];ring
  dg t _ := by
    convert! ((((hasDerivAt_id' t).const_mul s).const_sub 1).rpow_const
      (.inr (by linarith : 1 ≤ q+1))).const_mul (-s*(q+2)) using 1
    rw [add_sub_cancel_right];ring
  dh t ht := by
    convert! ((((hasDerivAt_id' t).const_mul s).const_sub 1).rpow_const
      (p:=q) (.inl (base_pos hs ht).ne')).const_mul (s^2*(q+2)*(q+1)) using 1
    unfold factor;ring
  di t ht := by
    convert! ((((hasDerivAt_id' t).const_mul s).const_sub 1).rpow_const
      (p:=q-1) (.inl (base_pos hs ht).ne')).const_mul (-24*factor q*s^3) using 1
    rw [show q-1-1=q-2 by ring];ring

theorem neg_tangent {r t : ℝ} (hr : r ≤ 0) (ht : 0 < 1-t) :
    1-r*t ≤ (1-t)^r := by
  rw [rpow_def_of_pos ht]
  linarith only [mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos ht) hr,
    add_one_le_exp (log (1-t)*r)]

theorem curve_coeff (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1) :
    (curve hq hs).thirdCoeff ≤ -4*factor q*s^3 := by
  let a := basisJet (1/s) 0 0 0 0 (-factor q*(1-q)*s^4)
  have hh : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith)
  have hi (t) (ht : t < 1/s) : ((curve hq hs).diff a).i t ≤ 6*(-4*factor q*s^3) := by
    have h := neg_tangent (t:=s*t) (show q-1 ≤ 0 by linarith) (base_pos hs ht)
    have h0 := factor_pos hq
    simp only [Jet.diff,curve,a,basisJet]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ factor q*s^3)]
  have hj := ((curve hq hs).diff a).coeff_bound hh hi
  simp only [Jet.thirdCoeff,Jet.first,Jet.diff,a,basisJet,basis,weight] at hj ⊢
  linarith only [hj]

def Jet.plus {b : ℝ} (r t : Jet b) : Jet b where
  f x := r.f x + t.f x
  g x := r.g x + t.g x
  h x := r.h x + t.h x
  i x := r.i x + t.i x
  j x := r.j x + t.j x
  df x hx := (r.df x hx).add (t.df x hx)
  dg x hx := (r.dg x hx).add (t.dg x hx)
  dh x hx := (r.dh x hx).add (t.dh x hx)
  di x hx := (r.di x hx).add (t.di x hx)

def powerTerm (b c : ℝ) (n : ℕ) : Jet b where
  f x := c*x^(n+4)
  g x := c*(n+4)*x^(n+3)
  h x := c*(n+4)*(n+3)*x^(n+2)
  i x := c*(n+4)*(n+3)*(n+2)*x^(n+1)
  j x := c*(n+4)*(n+3)*(n+2)*(n+1)*x^n
  df x _ := by
    convert! (((hasDerivAt_id' x).pow (n+4)).const_mul c) using 1
    push_cast;ring
  dg x _ := by
    convert! (((hasDerivAt_id' x).pow (n+3)).const_mul (c*(n+4))) using 1
    push_cast;ring
  dh x _ := by
    convert! (((hasDerivAt_id' x).pow (n+2)).const_mul (c*(n+4)*(n+3))) using 1
    push_cast;ring
  di x _ := by
    convert! (((hasDerivAt_id' x).pow (n+1)).const_mul (c*(n+4)*(n+3)*(n+2))) using 1
    push_cast;ring

def tangent (q t : ℝ) := -(1-q)*(1+(2-q)*t/5)

theorem curve_tangent (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hy : s*y ≤ 1) :
    |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*tangent q (s*y) := by
  let c := -factor q*(1-q)*s^4
  let a := (powerTerm (1/s) c 0).plus (powerTerm (1/s) (c*(2-q)*s/5) 1)
  have hh : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by linarith)
  have hi (t) (ht : t < 1/s) : (curve hq hs).j t ≤ a.j t := by
    have h := neg_tangent (t:=s*t) (show q-2 ≤ 0 by linarith) (base_pos hs ht)
    have h0 := factor_pos hq
    have hd := sub_nonneg.mpr hu
    simp only [Jet.plus,curve,a,powerTerm,c]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ factor q*(1-q)*s^4)]
  have hr := (curve hq hs).residual a hh hi (y:=y) ((le_div_iff₀ hs).mpr (by rwa [mul_comm]))
  rw [abs_of_nonneg (sub_nonneg.mpr hy)]
  apply hr.trans
  apply le_of_eq
  apply congrArg ((curve hq hs).herm y+·)
  simp only [a,Jet.herm,Jet.plus,powerTerm,Jet.mean,Jet.first,Jet.second,Jet.thirdCoeff,basis,
    weight,tangent,c]
  push_cast
  ring

end EK.Slice
