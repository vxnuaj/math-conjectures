import EvenKhintchine.SimplexPath

/-! Concavity of the first divided difference by differentiation
in the scale parameter. -/
noncomputable section
namespace EK.Simplex
open Set Real
variable {a q x y r s : ℝ}

def divided (q t a : ℝ) := ((1+a*t)^q - (1-a*t)^q)/t
def dDivided (q t a : ℝ) := q*((1+a*t)^(q-1)+(1-a*t)^(q-1))

theorem divided_deriv (hq : 1 < q) (hx : 0 < x) (a : ℝ) :
    HasDerivAt (divided q x) (dDivided q x a) a := by
  have h := (hasDerivAt_id' a).mul_const x
  convert! (((h.const_add 1).rpow_const (p:=q) (Or.inr hq.le)).sub
    ((h.const_sub 1).rpow_const (p:=q) (Or.inr hq.le))).div_const x using 1
  unfold dDivided;field_simp;ring

theorem combo {a : ℝ} (he : r+s=1) (x y : ℝ) :
    1 + a*(r*x+s*y) = r*(1+a*x)+s*(1+a*y) ∧
    1 - a*(r*x+s*y) = r*(1-a*x)+s*(1-a*y) := by
  constructor <;> linarith only [he]

private theorem divided_step (hq : 1 < q) (hu : q < 2) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (hs : 0 < s) (he : r+s=1) :
    r*dDivided q x a + s*dDivided q y a ≤ dDivided q (r*x+s*y) a := by
  have c := Real.concaveOn_rpow (by linarith : 0 ≤ q-1) (by linarith : q-1 ≤ 1)
  have h1 := c.2 (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hx.1.le)))
    (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hy.1.le))) hr.le hs.le he
  have h2 := c.2 (mem_Ici.mpr (right_pos ha hx.2).le)
    (mem_Ici.mpr (right_pos ha hy.2).le) hr.le hs.le he
  simp only [smul_eq_mul] at h1 h2
  unfold dDivided
  rw [(combo he x y (a:=a)).1,(combo he x y (a:=a)).2]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith : 0 ≤ q)]

theorem concave_divided (hq : 1 < q) (hu : q < 2) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (hs : 0 < s) (he : r+s=1) :
    r*divided q x a + s*divided q y a ≤ divided q (r*x+s*y) a := by
  let t := r*x+s*y
  let F := fun b => divided q t b - (r*divided q x b + s*divided q y b)
  let G := fun b => dDivided q t b - (r*dDivided q x b + s*dDivided q y b)
  have ht : 0 < t := add_pos (mul_pos hr hx.1) (mul_pos hs hy.1)
  have hd (b) : HasDerivAt F (G b) b :=
    (divided_deriv hq ht b).sub (((divided_deriv hq hx.1 b).const_mul r).add
      ((divided_deriv hq hy.1 b).const_mul s))
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope F G ha.1
    (fun b _ => (hd b).continuousAt.continuousWithinAt) (fun b _ => hd b)
  have h1 : 0 ≤ G b := sub_nonneg.mpr (divided_step hq hu ⟨hb.1,hb.2.trans ha.2⟩ hx hy hr hs he)
  rw [hb',show F 0 = 0 by simp [F,divided],sub_zero,sub_zero] at h1
  rw [le_div_iff₀ ha.1,zero_mul] at h1
  exact sub_nonneg.mp h1

theorem concave_H (hq : 1 < q) (hu : q < 2) (ha : a ∈ Ioo (0:ℝ) 1) :
    StrictConcaveOn ℝ (Ioc (0:ℝ) 1) (fun t => H a t q/t) := by
  have he' (t : ℝ) (ht : 0 < t) : H a t q/t = divided q t a -
      ((1+a*t)^q + (1-a*t)^q) + 2*(1-a)^q*t^(q-1) := by
    rw [H,divided,rpow_sub_one ht.ne'];field_simp;ring
  refine ⟨convex_Ioc ..,?_⟩
  intro x hx y hy hxy r s hr hs he
  have h1 := concave_divided hq hu ha hx hy hr hs he
  have c := convexOn_rpow hq.le
  have h2 := c.2 (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hx.1.le)))
    (mem_Ici.mpr (add_nonneg zero_le_one (mul_nonneg ha.1.le hy.1.le))) hr.le hs.le he
  have h3 := c.2 (mem_Ici.mpr (right_pos ha hx.2).le)
    (mem_Ici.mpr (right_pos ha hy.2).le) hr.le hs.le he
  have h4 := (Real.strictConcaveOn_rpow (by linarith : 0 < q-1) (by linarith : q-1 < 1)).2
    (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hy.1.le) hxy hr hs he
  have hp : 0 < (1-a)^q := rpow_pos_of_pos (sub_pos.mpr ha.2) _
  simp only [smul_eq_mul] at h2 h3 h4 ⊢
  rw [he' x hx.1,he' y hy.1,he' _ (add_pos (mul_pos hr hx.1) (mul_pos hs hy.1)),
    (combo he x y (a:=a)).1,(combo he x y (a:=a)).2]
  linarith only [h1,h2,h3,mul_lt_mul_of_pos_left h4 hp]

theorem H_after (hq : 1 < q) (hu : q < 2) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (he : H a x q = 0) (hy : y ∈ Ioo x 1) : 0 < H a y q := by
  let r := (1-y)/(1-x)
  let s := (y-x)/(1-x)
  have hr : 0 < r := div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)
  have hs : 0 < s := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hx.2)
  have h0 := sub_pos.mpr hx.2
  have h1 : r+s=1 := by unfold r s;field_simp;ring
  have h2 : r*x+s*1=y := by unfold r s;field_simp;ring
  have hh := (concave_H hq hu ha).2 (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1,hx.2.le⟩)
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) hx.2.ne hr hs h1
  simp only [smul_eq_mul,he,H_end,zero_div,mul_zero,add_zero,h2] at hh
  rwa [lt_div_iff₀ (hx.1.trans hy.1),zero_mul] at hh

end EK.Simplex
