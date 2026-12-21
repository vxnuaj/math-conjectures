import EvenKhintchine.Lobe

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set
variable {m k j : ℕ} {p B u : ℝ}

def jump (m : ℕ) := fun x => power m 1 x - signed m x
def jumpRay (m : ℕ) (p : ℝ) := outer m 0 p (jump m)
def jumpCell (m k : ℕ) (p : ℝ) := cell m k (weigh p (jump m))

theorem jumpCell_error (hm : 0 < m) (hp : p ∈ Icc (2:ℝ) 3) (k : ℕ) :
    |jumpCell m k p - J m*(Minor.wt p (center k)*(1-phase m k))| ≤ 8/√m*drift := by
  have he (x) (hx : x ∈ lobe k) :
      |jump m x - cos (x-center k)^m*(1-phase m k)| ≤
      0 * |x-center k| * exp (-((m:ℝ)*(x-center k)^2)/32) := by
    rw [jump,power_lobe_eq m hx,signed_lobe_eq m k]
    ring_nf; simp
  refine (weighted_cell_error hm hp
    ((power_cont m 1).sub (signed_cont m)).measurable (le_refl 0) he).trans ?_
  apply mul_le_mul_of_nonneg_right _ drift_nn
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [abs_sub (1:ℝ) (phase m k),phase_abs m k,abs_one (α:=ℝ)]

def errK (k : ℕ) (B : ℝ) := (edge (k+1))^2*exp ((edge (k+1))^2*B/2)

theorem errK_nn (k : ℕ) (B : ℝ) : 0 ≤ errK k B := by unfold errK; positivity

theorem errK_le (k : ℕ) (hB : 0 ≤ B) : (edge (k+1))^2 ≤ errK k B :=
  le_mul_of_one_le_right (sq_nonneg _) (one_le_exp_iff.mpr (by positivity))

namespace Pattern
variable (a : Pattern m)

def delta (x : ℝ) := signed m x - a.P x
def amp (k : ℕ) := phase m k * (1 - cf a.off (center k))
def piece (k : ℕ) (p : ℝ) := cell m k (weigh p a.delta)
def bill (k : ℕ) (p : ℝ) := jumpCell m k p + a.piece k p

theorem delta_cont : Continuous a.delta := (signed_cont _).sub a.P_cont

theorem delta_abs (x : ℝ) : |a.delta x| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [signed_abs m x,a.P_abs x])

theorem amp_bound (k : ℕ) : |a.amp k| ≤ a.w * (center k)^2 / 2 := by
  rw [amp,abs_mul,phase_abs,one_mul,← a.w_off]
  exact cf_small _ _

theorem amp_quadratic (k : ℕ) :
    |a.amp k - phase m k * (a.w*(center k)^2/2)| ≤ (a.w*(center k)^2)^2 := by
  rw [amp,← mul_sub,abs_mul,phase_abs,one_mul,← a.w_off]
  rw [show 1-cf a.off (center k)-mass a.off*(center k)^2/2 =
    -(cf a.off (center k)-1+mass a.off*(center k)^2/2) by ring,abs_neg]
  exact cf_quadratic _ _

private theorem lobe_error (hm : 4 ≤ m) (hB : a.w ≤ B) (hu : u ∈ Transition.lobe k) :
    |a.delta u - cos (u-center k)^m*a.amp k| ≤
      (7*errK k B*a.w) * |u-center k| * exp (-((m:ℝ)*(u-center k)^2)/32) := by
  let v := u-center k
  let r := edge (k+1)
  let g := exp (-((m:ℝ)*v^2)/32)
  have hv : |v| ≤ π/2 := (lobe_mem hu).2
  have hw := a.w_nn
  have hr : 1 ≤ r := edge_one _
  have hc : center k ≤ r := by unfold r edge center;linarith [pi_pos]
  have hc' := center_ge k
  have hu' := lobe_ge hu
  have hu'' : u ≤ r := hu.2
  have hg : |cos v^m| ≤ g := (Pattern.cos_power_bound m hv).trans
    (exp_le_exp.mpr (by linarith [show 0 ≤ (m:ℝ)*v^2 by positivity]))
  have hf : |a.P u - signed m u * cf a.off u| ≤ 5*errK k B*a.w*|v| * g := by
    have he : u = v + ↑(k+1:ℕ)*π := by unfold v center;ring
    have hh := a.lobe (by omega) (k+1) hv he
    rw [← mul_pow, ← cos_add_nat_mul_pi,← he] at hh
    have hq : |u|/2+4*u^2 ≤ 5*r^2 := by rw [abs_of_pos (by linarith : 0<u)];nlinarith
    have hx : exp (-((m:ℝ)-2)*v^2/16+u^2*a.w/2) ≤ exp (r^2*B/2)*g := by
      unfold g;rw [← exp_add,exp_le_exp]
      have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
      linarith only [mul_le_mul (show u^2 ≤ r^2 by nlinarith) hB hw (sq_nonneg _),
        mul_le_mul_of_nonneg_right hm' (sq_nonneg v)]
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hq hw) hx (exp_pos _).le (by positivity))
      (abs_nonneg v)).trans_eq (by unfold errK r;ring))
  have hd := cf_diff a.off u (center k)
  rw [a.w_off,abs_of_pos (by linarith : 0<u),abs_of_pos (by linarith : 0<center k)] at hd
  have hm' : |signed m u| ≤ g := by rw [signed_lobe_eq m k,abs_mul,phase_abs,mul_one];exact hg
  have hz : |cf a.off u - cf a.off (center k)| ≤ |v| * (2*errK k B) * a.w :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [show r^2 ≤ errK k B from errK_le k (hw.trans hB)]) (abs_nonneg _)) hw)
  have ht := mul_le_mul hm' hz (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul] at ht
  change |a.delta u - cos v^m*a.amp k| ≤ (7*errK k B*a.w)*|v| * g
  rw [show a.delta u - cos v^m*a.amp k =
    -(a.P u - signed m u * cf a.off u) -
      signed m u * (cf a.off u - cf a.off (center k)) by
        unfold delta amp v;rw [signed_lobe_eq m k];ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith only [hf,ht]

theorem piece_error (hm : 4 ≤ m) (hp : p ∈ Icc (2:ℝ) 3) (hB : a.w ≤ B) (k : ℕ) :
    |a.piece k p - J m*(Minor.wt p (center k)*a.amp k)| ≤
      9*errK k B*a.w/√m*drift := by
  have hw := a.w_nn
  have hr := errK_nn k B
  refine (weighted_cell_error (by omega : 0 < m) hp a.delta_cont.measurable (by positivity)
    (fun _ hu => a.lobe_error hm hB (k:=k) hu)).trans ?_
  have hh : (center k)^2 ≤ errK k B := by
    refine le_trans ?_ (errK_le k (hw.trans hB))
    apply pow_le_pow_left₀ (by linarith [center_ge k])
    unfold center edge;linarith [pi_pos]
  apply mul_le_mul_of_nonneg_right _ drift_nn
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [a.amp_bound k,mul_le_mul_of_nonneg_left hh hw]
end Pattern
end EK.Transition
