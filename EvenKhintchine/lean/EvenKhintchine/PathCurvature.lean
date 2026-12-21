import EvenKhintchine.PathMass

noncomputable section
namespace EK.Lattice
open Real Set
variable {m : ℕ} {k q a b x y : ℝ}

theorem pair_convex (hk : 2 ≤ k) (hq : 0 < q) (hu : q ≤ 1) :
    ConvexOn ℝ (Icc (k-1) (k+1))
      (fun z => k*z^(q+1) - q/4*k^q*z^2) := by
  let g := fun z => k*(q+1)*z^q - q/2*k^q*z
  have hd (z : ℝ) (hz : z ∈ Icc (k-1) (k+1)) :
      HasDerivAt (fun u => k*u^(q+1) - q/4*k^q*u^2) (g z) z := by
    have h := hasDerivAt_id' z
    have h0 : 0 < z := by linarith [hz.1]
    convert! (((h.rpow_const (p:=q+1) (.inl h0.ne')).const_mul k).sub
      ((h.pow 2).const_mul (q/4*k^q))) using 1
    unfold g;rw [add_sub_cancel_right];ring
  have hd' (z : ℝ) (hz : z ∈ Icc (k-1) (k+1)) :
      HasDerivAt g (k*(1+q)*(q*z^(q-1)) - q/2*k^q) z := by
    have h := hasDerivAt_id' z
    have h0 : 0 < z := by linarith [hz.1]
    convert! (((h.rpow_const (p:=q) (.inl h0.ne')).const_mul (k*(q+1))).sub
      (h.const_mul (q/2*k^q))) using 1
    ring
  have hg : MonotoneOn g (Icc (k-1) (k+1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd' z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd' z (interior_subset hz)).deriv]
    exact sub_nonneg.mpr (bound_curvature hk hq hu (interior_subset hz))
  apply MonotoneOn.convexOn_of_deriv (convex_Icc ..)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro z hz w hw he
  rw [(hd z (interior_subset hz)).deriv,(hd w (interior_subset hw)).deriv]
  exact hg (interior_subset hz) (interior_subset hw) he

def diffPow (q k t : ℝ) := ((k+t)^(q+1)-(k-t)^(q+1))/t
def atom (m : ℕ) (q t k : ℝ) := (m:ℝ)/2*diffPow q k t - k*twoAt (q+1) t k

theorem concave_diffPow (hk : 2 ≤ k) (hq : 0 < q) (hu : q < 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
    a*diffPow q k x+b*diffPow q k y ≤ diffPow q k (a*x+b*y) := by
  have hk0 : 0 < k := by linarith
  have hh : 1/k ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one hk0).mpr (by linarith)⟩
  have h1 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      diffPow q k t = k^(q+1)*Simplex.divided (q+1) t (1/k) := by
    rw [diffPow,Simplex.divided,← mul_div_assoc,mul_sub,
      ← mul_rpow hk0.le (by have := ht.1; positivity),
      ← mul_rpow hk0.le (Simplex.right_pos hh ht.2).le,
      show k*(1+1/k*t)=k+t by field_simp,
      show k*(1-1/k*t)=k-t by field_simp]
  have h2 := Simplex.concave_divided (by linarith : 1 < q+1) (by linarith) hh hx hy ha hb he
  have hz : a*x+b*y ∈ Ioc (0:ℝ) 1 := (convex_Ioc ..) hx hy ha.le hb.le he
  rw [h1 x hx,h1 y hy,h1 _ hz]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ k^(q+1) by positivity)]

theorem atom_concave (m : ℕ) (hk : 2 ≤ k) (hq : 0 < q) (hu : q < 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
    a*atom m q x k + b*atom m q y k + (q/4*(a*x^2+b*y^2-(a*x+b*y)^2))*k^q ≤
      atom m q (a*x+b*y) k := by
  have hc := pair_convex hk hq hu.le
  have h1 := hc.2 (show k+x ∈ Icc (k-1) (k+1) from
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (show k+y ∈ Icc (k-1) (k+1) from ⟨by linarith [hy.1],by linarith [hy.2]⟩) ha.le hb.le he
  have h2 := hc.2 (show k-x ∈ Icc (k-1) (k+1) from
    ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    (show k-y ∈ Icc (k-1) (k+1) from ⟨by linarith [hy.2],by linarith [hy.1]⟩) ha.le hb.le he
  simp only [smul_eq_mul] at h1 h2
  have h3 := congrArg (fun z => z*k) he
  rw [show a*(k+x)+b*(k+y)=k+(a*x+b*y) by linarith only [h3]] at h1
  rw [show a*(k-x)+b*(k-y)=k-(a*x+b*y) by linarith only [h3]] at h2
  have h4 := mul_le_mul_of_nonneg_left (concave_diffPow hk hq hu hx hy ha hb he) (Nat.cast_nonneg (α:=ℝ) m)
  unfold atom twoAt
  linarith only [h1,h2,h4,congrArg (fun z => z*q*k^q*k^2) he]

end EK.Lattice
