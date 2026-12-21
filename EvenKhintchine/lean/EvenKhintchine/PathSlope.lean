import EvenKhintchine.PathCurvature

noncomputable section
namespace EK.Lattice
open Real Set
variable {m : ℕ} {q a b x y : ℝ}

def H (m : ℕ) (q t : ℝ) := (m:ℝ)*atZero m*t^q + off m (atom m q t)

theorem H_end (he : Even m) (q : ℝ) : H m q 1 = 0 := by
  let f := fun x : ℝ => x^(q+1)
  have hh : off m (atom m q 1) =
      ((m:ℝ)+1)/2*off m (fun k => f (k+1)-f (k-1)) -
      1/2*off m (fun k => (k+1)*f (k+1)+(k-1)*f (k-1)) := by
    rw [← off_mul,← off_mul,← off_sub]
    apply off_congr he
    intro k _
    unfold atom diffPow twoAt f
    ring
  have h := exchange_off he f
  rw [show f 1 = 1 by unfold f;rw [one_rpow]] at h
  rw [H,one_rpow,hh]
  linarith only [h]

theorem H_concave (he : Even m) (hm : 2 ≤ m) (hq : 0 < q) (hu : q < 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a*H m q x + b*H m q y + q*(m:ℝ)^(q/2)/64*(a*x^2+b*y^2-(a*x+b*y)^2)
      ≤ H m q (a*x+b*y) := by
  have h0 := off_mono he (fun _ hk => atom_concave m hk hq hu hx hy ha hb hab)
  rw [off_add,off_add,off_mul,off_mul,off_mul] at h0
  have h1 := (concaveOn_rpow hq.le hu.le).2 (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hy.1.le)
    ha.le hb.le hab
  have h2 := (convexOn_pow 2 (𝕜:=ℝ)).2 (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hy.1.le)
    ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (off_lower he (by omega) hq hu.le)
    (mul_nonneg (show 0 ≤ q/4 by positivity) (sub_nonneg.mpr h2))
  have hp := zero_pos hm he
  unfold H
  linarith only [h0,h3,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m:ℝ)*atZero m)]

theorem H_slope (he : Even m) (hm : 2 ≤ m) (hq : 0 < q) (hu : q < 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo x 1) :
    H m q x/(1-x) + q*(m:ℝ)^(q/2)/64*(y-x) ≤ H m q y/(1-y) := by
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have h0 := sub_pos.mpr hx.2
  have h1 := sub_pos.mpr hy.2
  have ha : 0 < a := div_pos h1 h0
  have hb : 0 < b := div_pos (sub_pos.mpr hy.1) h0
  have hab : a+b=1 := by unfold a b;field_simp;ring
  have hz : a*x+b*1=y := by unfold a b;field_simp;ring
  have hv : a*x^2+b*1^2-y^2=(y-x)*(1-y) := by unfold a b;field_simp;ring
  have hh := H_concave he hm hq hu (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1,hx.2.le⟩)
    (right_mem_Ioc.mpr zero_lt_one) ha hb hab
  rw [hz,hv,H_end he,mul_zero,add_zero] at hh
  rw [le_div_iff₀ h1]
  unfold a at hh
  apply le_trans _ hh
  exact le_of_eq (by ring)

end EK.Lattice
