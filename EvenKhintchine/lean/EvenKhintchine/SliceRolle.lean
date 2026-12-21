import EvenKhintchine.ShiftRolle

/-! Two double interpolation nodes. The right endpoint can be singular
for derivatives of order three and higher. -/
noncomputable section
namespace EK.Slice
open Set Real

structure Jet (b : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  df : ∀ x, x ≤ b → HasDerivAt f (g x) x
  dg : ∀ x, x ≤ b → HasDerivAt g (h x) x
  dh : ∀ x, x < b → HasDerivAt h (i x) x
  di : ∀ x, x < b → HasDerivAt i (j x) x

variable {b : ℝ}

def Jet.diff (r s : Jet b) : Jet b where
  f x := r.f x - s.f x
  g x := r.g x - s.g x
  h x := r.h x - s.h x
  i x := r.i x - s.i x
  j x := r.j x - s.j x
  df x hx := (r.df x hx).sub (s.df x hx)
  dg x hx := (r.dg x hx).sub (s.dg x hx)
  dh x hx := (r.dh x hx).sub (s.dh x hx)
  di x hx := (r.di x hx).sub (s.di x hx)

private theorem between {f g : ℝ → ℝ} (df : ∀ x, x ≤ b → HasDerivAt f (g x) x)
    {x y : ℝ} (h : x < y) (hy : y ≤ b) (f₁ : f x = 0) (f₂ : f y = 0) :
    ∃ z ∈ Ioo x y, g z = 0 :=
  exists_hasDerivAt_eq_zero h (fun _ hz => (df _ (hz.2.trans hy)).continuousAt.continuousWithinAt)
    (f₁.trans f₂.symm) (fun _ hz => df _ (hz.2.le.trans hy))

private theorem inner {f g : ℝ → ℝ} (df : ∀ x, x < b → HasDerivAt f (g x) x)
    {x y : ℝ} (h : x < y) (hy : y < b) (f₁ : f x = 0) (f₂ : f y = 0) :
    ∃ z ∈ Ioo x y, g z = 0 :=
  between (b:=y) (fun _ ht => df _ (ht.trans_lt hy)) h le_rfl f₁ f₂

theorem Jet.third (r : Jet b) (hb : 1 ≤ b)
    (h₁ : r.f (-1) = 0) (h₂ : r.f 1 = 0) (h₃ : r.g (-1) = 0) (h₄ : r.g 1 = 0) :
    ∃ x < b, r.i x = 0 := by
  obtain ⟨t,ht,ft⟩ := between r.df (by norm_num : (-1:ℝ)<1) hb h₁ h₂
  obtain ⟨l,hl,gl⟩ := between r.dg ht.1 (ht.2.le.trans hb) h₃ ft
  obtain ⟨u,hu,gu⟩ := between r.dg ht.2 hb ft h₄
  have hu' := hu.2.trans_le hb
  obtain ⟨x,hx,h⟩ := inner r.dh (hl.2.trans hu.1) hu' gl gu
  exact ⟨x,hx.2.trans hu',h⟩

private theorem four (r : Jet b) {x y z w : ℝ}
    (h₁ : x < y) (h₂ : y < z) (h₃ : z < w) (h₄ : w ≤ b)
    (f₁ : r.g x = 0) (f₂ : r.g y = 0) (f₃ : r.g z = 0) (f₄ : r.g w = 0) :
    ∃ t < b, r.j t = 0 := by
  obtain ⟨u,hu,gu⟩ := between r.dg h₁ (h₂.le.trans (h₃.le.trans h₄)) f₁ f₂
  obtain ⟨v,hv,gv⟩ := between r.dg h₂ (h₃.le.trans h₄) f₂ f₃
  obtain ⟨s,hs,gs⟩ := between r.dg h₃ h₄ f₃ f₄
  have hs' := hs.2.trans_le h₄
  obtain ⟨l,hl,gl⟩ := inner r.dh (hu.2.trans hv.1) (hv.2.trans (h₃.trans_le h₄)) gu gv
  obtain ⟨m,hm,gm⟩ := inner r.dh (hv.2.trans hs.1) hs' gv gs
  have hm' := hm.2.trans hs'
  obtain ⟨t,ht,h⟩ := inner r.di (hl.2.trans hm.1) hm' gl gm
  exact ⟨t,ht.2.trans hm',h⟩

theorem Jet.fourth (r : Jet b) (hb : 1 ≤ b)
    (h₁ : r.f (-1) = 0) (h₂ : r.f 1 = 0) (h₃ : r.g (-1) = 0) (h₄ : r.g 1 = 0)
    {y : ℝ} (hy : y ≤ b) (hl : y ≠ -1) (hr : y ≠ 1) (fy : r.f y = 0) :
    ∃ x < b, r.j x = 0 := by
  rcases lt_or_gt_of_ne hl with h|h
  · obtain ⟨l,hL,fL⟩ := between r.df h (by linarith) fy h₁
    obtain ⟨u,hu,fu⟩ := between r.df (by norm_num : (-1:ℝ)<1) hb h₁ h₂
    exact four r hL.2 hu.1 hu.2 hb fL h₃ fu h₄
  rcases lt_or_gt_of_ne hr with h'|h'
  · obtain ⟨l,hL,fL⟩ := between r.df h hy h₁ fy
    obtain ⟨u,hu,fu⟩ := between r.df h' hb fy h₂
    exact four r hL.1 (hL.2.trans hu.1) hu.2 hb h₃ fL fu h₄
  obtain ⟨l,hL,fL⟩ := between r.df (by norm_num : (-1:ℝ)<1) hb h₁ h₂
  obtain ⟨u,hu,fu⟩ := between r.df h' hy h₂ fy
  exact four r hL.1 hL.2 hu.1 (hu.2.le.trans hy) h₃ fL h₄ fu

end EK.Slice
