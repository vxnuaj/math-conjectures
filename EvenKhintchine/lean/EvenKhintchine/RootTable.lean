import EvenKhintchine.RootChecks
import EvenKhintchine.RootGrid

noncomputable section
namespace EK.SqrtChord
open Real Minor Cert
variable {x y z r : ℝ}

def Paid (x r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ l h b k : ℕ, 0 < l → 0 < h → l/1000 ≤ x → x ≤ h/1000 →
    (h/1000:ℝ)^2/2 ≤ b/10 → (1:ℝ) ≤ b/10 → k*4000 ≤ 268*total l h b 132 →
    sc k ≤ r

private theorem paid_box {l u : ℝ} (hl : 0 < l) (hb : 0 ≤ lead l) (hx : l ≤ x)
    (hx' : x ≤ u) (h : x < y) (h' : y < z) (hy : y^2 = 6)
    {k : ℝ} (hk : 0 ≤ k) (hw : Check l u k) (hr : k ≤ r) :
    0 ≤ chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z + mass x y z*r := by
  have hm : 0 ≤ mass x y z :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  exact (box hl hb hx hx' h h' hy hk hw).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hm))

set_option maxHeartbeats 2400000 in
theorem last_intervals (hx : 2240/1000 ≤ x) (h : x < y) (h' : y < z)
    (hy : y^2 = 6) (hr : 0 ≤ r) :
    0 ≤ chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z + mass x y z*r := by
  rcases le_total x (2260/1000) with hu|hx
  · exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      le_rfl interval_2240 hr
  rcases le_total x (2290/1000) with hu|hx
  · exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      le_rfl interval_2260 hr
  rcases le_total x (2330/1000) with hu|hx
  · exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      le_rfl interval_2290 hr
  rcases le_total x (2380/1000) with hu|hx
  · exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      le_rfl interval_2330 hr
  have hu : x ≤ 2450/1000 := by nlinarith
  exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
    le_rfl interval_2380 hr

set_option maxHeartbeats 3200000 in
theorem intervals (hx : 1322/1000 ≤ x) (h : x < y) (h' : y < z)
    (hy : y^2 = 6) (hr : Paid x r) :
    0 ≤ chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z + mass x y z*r := by
  rcases le_total x (1380/1000) with hu|hx
  · have hd := hr.2 1322 1380 10 15500000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_1322
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_1322 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (1500/1000) with hu|hx
  · have hd := hr.2 1380 1500 12 9000000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_1380
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_1380 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (1660/1000) with hu|hx
  · have hd := hr.2 1500 1660 14 5000000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_1500
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_1500 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (1850/1000) with hu|hx
  · have hd := hr.2 1660 1850 18 2200000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_1660
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_1660 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (2000/1000) with hu|hx
  · have hd := hr.2 1850 2000 20 800000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_1850
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_1850 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (2100/1000) with hu|hx
  · have hd := hr.2 2000 2100 23 220000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_2000
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_2000 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (2170/1000) with hu|hx
  · have hd := hr.2 2100 2170 24 70000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_2100
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_2100 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (2210/1000) with hu|hx
  · have hd := hr.2 2170 2210 25 20000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_2170
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_2170 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  rcases le_total x (2240/1000) with hu|hx
  · have hd := hr.2 2210 2240 26 4000 (by decide) (by decide)
      (by push_cast; exact hx) (by push_cast; exact hu) (by norm_num) (by norm_num) lower_2210
    exact paid_box (by norm_num) (by norm_num [lead,coeff1,coeff2]) hx hu h h' hy
      (by norm_num) interval_2210 (by simpa only [sc,W,Nat.cast_ofNat] using hd)
  exact last_intervals hx h h' hy hr.1

end EK.SqrtChord
