import EvenKhintchine.LatticeMoment

noncomputable section
namespace EK.Lattice
open Real Set
variable {m : ℕ} {a k q : ℝ}

def gap (m : ℕ) (p : ℝ) := moment (flat (m+1)) p - moment (flat m) p

def remainderCell (a q k : ℝ) := twoAt (q+2) 1 k - k^(q+2) - lambda a q*B q k

theorem gap_eq (hm : 2 ≤ m) (he : Even m) (hq : 0 < q) :
    (m:ℝ)^(r q)*gap m (q+2) =
      atZero m*(1-lambda m q*r q)+off m (remainderCell m q) := by
  have hr : 0 < r q := by unfold r;positivity
  let c := ((m:ℝ)/(m+1))^(r q)
  have hh : (m:ℝ)^(r q)*gap m (q+2) = c*raw (m+1) (q+2)-raw m (q+2) := by
    rw [gap,raw_moment (by omega),raw_moment (by omega),Nat.cast_succ]
    dsimp [c]
    rw [div_rpow (by positivity) (by positivity),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    ring
  have hc : c*raw (m+1) (q+2) =
      raw (m+1) (q+2) - lambda m q*(atZero m*r q+off m (B q)) := by
    rw [lambda,div_mul_eq_mul_div,mul_comm ((m:ℝ)+1),mul_assoc,← raw_exchange he]
    dsimp [c]
    field_simp
    ring
  rw [hh,hc,raw_off he (by positivity),next_raw he]
  unfold remainderCell
  rw [off_sub,off_sub,off_mul]
  ring

theorem gap_at_zero (ha : 2 ≤ a) (hq : 0 < q) :
    1-lambda a q*r q = -(factor q*q)*Z a q := by
  have hr : 0 < r q := by unfold r;positivity
  have hf := factor_pos hq
  rw [lambda,div_mul_cancel₀ _ hr.ne',Z,loss,
    show 1-1/(a+1)=a/(a+1) by field_simp;ring,
    show r q=q/2+1 by unfold r;ring,rpow_add_one (by positivity : a/(a+1) ≠ 0)]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem cell_formula (ha : 2 ≤ a) (hq : 0 < q) (hk : 2 ≤ k) :
    2*remainderCell a q k = factor q*q*
      (rate a q*cellMass q k + (1/12)*((k-1)^(q-1)-(k+1)^(q-1)) + R q k) := by
  rw [R_explicit hk hq,cellMass_formula hq.le hk,rate_formula ha hq,
    remainderCell,twoAt,B,factor,r]
  field_simp
  ring

theorem boundary (he : Even m) (q : ℝ) :
    off m (fun k => (k-1)^(q-1)-(k+1)^(q-1)) =
      (2*m*atZero m - off m (ends q))/((m:ℝ)+1) := by
  have h := exchange_off he (fun x => x^(q-1))
  have hh : off m (fun k => (k+1)*(k+1)^(q-1)+(k-1)*(k-1)^(q-1)) = off m (ends q) := by
    apply off_congr he
    intro k hk
    rw [mul_comm (k+1),mul_comm (k-1),← rpow_add_one (by linarith : k+1 ≠ 0),
      ← rpow_add_one (by linarith : k-1 ≠ 0),sub_add_cancel,ends,add_comm]
  rw [hh,one_rpow,off_sub] at h
  rw [off_sub,eq_div_iff (by positivity)]
  linarith only [h]

theorem gap_formula (hm : 2 ≤ m) (he : Even m) (hq : 0 < q) :
    2*(m:ℝ)^(r q)*gap m (q+2) = factor q*q*score m q := by
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h := off_congr he (fun _ hk => cell_formula hr hq hk)
  rw [off_mul,off_mul,off_add,off_add,off_mul,off_mul,boundary he] at h
  rw [mul_assoc 2,gap_eq hm he hq,gap_at_zero hr hq,mul_add 2,h,score]
  unfold mainTerm
  rw [off_sub,off_mul,off_mul]
  field_simp
  ring

end EK.Lattice
