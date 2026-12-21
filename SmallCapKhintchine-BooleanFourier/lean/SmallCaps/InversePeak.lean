import SmallCaps.InverseMass

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

/-! Localize using the minimum of a continuous periodic dissipation.
A single rounded vector suffices throughout the relevant window. -/

def box := Set.Icc (-((1:ℝ)/4)) (1/4)

structure Anchor (d : Vec n) (z : ℝ) (p : Fin n → ℤ) : Prop where
  mem : z ∈ box
  least : ∀ t ∈ box, diss d (π+z) ≤ diss d (π+t)
  near : ∀ i, |d i*(π+z)-(p i:ℝ)*π| ≤ π/2

theorem anchor (d : Vec n) : ∃ z p, Anchor d z p := by
  have h : Continuous (fun t => diss d (π+t)) := by unfold diss; fun_prop
  obtain ⟨z,hz,hl⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr
    (by norm_num : -((1:ℝ)/4) ≤ 1/4)) h.continuousOn
  refine ⟨z,fun i => round (d i*(π+z)/π),hz,fun _ ht => hl ht,?_⟩
  intro i
  have he := abs_sub_round (d i*(π+z)/π)
  have hh := mul_le_mul_of_nonneg_right he pi_pos.le
  rw [show |d i*(π+z) - (round (d i*(π+z)/π):ℝ)*π| =
    |d i*(π+z)/π-(round (d i*(π+z)/π):ℝ)| *π by
      nth_rw 1 [← div_mul_cancel₀ (d i*(π+z)) pi_pos.ne']
      rw [← sub_mul,abs_mul,abs_of_pos pi_pos]]
  linarith only [hh]

theorem sine_pair (x y : ℝ) :
    sin (x-y)^2 ≤ 2*sin x^2+2*sin y^2 := by
  rw [sin_sub]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one x) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one y) 2
  rw [sq_abs,one_pow] at h1 h2
  linarith only [sq_nonneg (sin x*cos y+cos x*sin y),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (sin y)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (sin x))]

theorem diss_pair (d : Vec n) (t z : ℝ) :
    diss d (t-z) ≤ 2*diss d (π+t)+2*diss d (π+z) := by
  unfold diss
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show d i*(t-z) = d i*(π+t)-d i*(π+z) by ring]
  exact sine_pair _ _

theorem Anchor.localize (h : Anchor d z p) (H : Row d B) (ht : t ∈ box) :
    |cubeCos d (π+t)| ≤ env 16 ((t-z)/B) := by
  have hz := h.mem
  have he : |t-z| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,hz.1,hz.2]
  apply (cos_decay _ _).trans
  exact exp_le_exp.mpr (by linarith only [H.center he,diss_pair d t z,h.least t ht])

theorem narrow (hb : 0 < B) (hh : √B/20 ≤ |t-z|) :
    env 16 ((t-z)/B) ≤ 500000*fee B z t := by
  let x := (t-z)/B
  have h1 := env_bound (by norm_num : (0:ℝ) < 16) x (by decide : 0 < 1)
  have h2 := env_bound (by norm_num : (0:ℝ) < 16) x (by decide : 0 < 2)
  norm_num at h1 h2
  have h3 : 1 ≤ 400*B*x^2 := by
    have he := pow_le_pow_left₀ (by positivity) hh 2
    rw [div_pow,sq_sqrt hb.le,sq_abs] at he
    unfold x
    field_simp
    linarith only [he]
  have he := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ (1+x^2)*env 16 x by have := env_pos 16 x; positivity)
  change env 16 x ≤ 500000*(B*bump x)
  unfold bump
  rw [mul_one_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he,hb,mul_le_mul_of_nonneg_left h1 hb.le,mul_le_mul_of_nonneg_left h2 hb.le]

theorem Anchor.near_bound (h : Anchor d z p) (H : Row d B) (hh : |t-z| ≤ √B/20) (i : Fin n) :
    |d i*(π+t)-(p i:ℝ)*π| ≤ 11*π/20 := by
  rw [show d i*(π+t)-(p i:ℝ)*π = d i*(π+z)-(p i:ℝ)*π + d i*(t-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [h.near i,H.coord i,mul_le_mul_of_nonneg_left hh (abs_nonneg (d i)),pi_gt_three]

end SmallCaps.QI

