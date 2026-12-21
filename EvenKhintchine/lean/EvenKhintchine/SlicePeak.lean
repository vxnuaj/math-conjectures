import EvenKhintchine.SliceCells
import EvenKhintchine.SliceShape

noncomputable section
namespace EK.Slice
open Real Set

variable {q r : ℝ}

def bend (q r : ℝ) := 3*(r-1)^2/denom q r
def edge (q r : ℝ) := r-(2*r*q*drift q+(1+q/2)*bend q r)/((q+1)*(q+2))
def peak (q r : ℝ) := 2^q*((r^q-1)/q+1+r)/((q+1)*(q+2))

theorem peak_le (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r) :
    peak q r ≤ mix q (edge q r) (2*r/3) := by
  have he := pade_upper hq hu hr
  have hf : (r^q-1)/q+1+r ≤ 2*r-(1-q)*bend q r := by
    rw [← le_sub_iff_add_le,← le_sub_iff_add_le,div_le_iff₀ hq]
    unfold bend
    unfold pade at he
    linear_combination he
  have hd := denom_pos hq.le hu hr
  have hc : 0 ≤ (1-q)*bend q r :=
    mul_nonneg (sub_nonneg.mpr hu) (by unfold bend;positivity)
  obtain ⟨h1,h2⟩ := two_power hq hu
  have ht : 0 < (q+1)*(q+2) := by positivity
  unfold peak
  rw [div_le_iff₀ ht]
  have ha : mix q (edge q r) (2*r/3)*((q+1)*(q+2)) =
      2*r*(1+7/10*q+3/10*q^2)-(1+q/2)*((1-q)*bend q r) := by
    unfold mix edge drift
    field_simp;ring
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (2:ℝ)^q),
    mul_le_mul_of_nonneg_right h1 hc,mul_le_mul_of_nonneg_left h2 hr]

theorem edge_small (l : Bool) (hq : 0 < q) (hu : q ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1) :
    6*edge q r ≤ (1+r)^2*lowerPoly l (1+2*r) := by
  have h : 0 ≤ reduced l q r := by
    cases l
    · exact reduced0 hq.le hu hr ht
    · exact reduced1 hq.le hu hr ht
  have hd := denom_pos hq.le hu hr
  unfold edge bend
  field_simp
  unfold reduced at h
  rw [mul_comm (2:ℝ) r] at h
  linarith only [h]

theorem edge_large (hq : 0 < q) (hu : q ≤ 1) (hr : 1 ≤ r) :
    edge q r ≤ r-3*(r-1)^2/(12+8*(r-1)) := by
  have hp : 0 ≤ r := by linarith
  have hd := denom_pos hq.le hu hp
  have hd0 := denom_pos (le_refl (0:ℝ)) zero_le_one hp
  have h0 : bend 0 r ≤ bend q r := by
    unfold bend
    exact div_le_div_of_nonneg_left (by positivity) hd (by unfold denom;nlinarith)
  have h1 : bend 0 r ≤ 3*r/4 := by
    unfold bend
    rw [div_le_iff₀ hd0]
    unfold denom
    nlinarith
  have h2 : 0 ≤ 2*drift q-3/4*(1+q/2) := by unfold drift;linarith
  rw [show 3*(r-1)^2/(12+8*(r-1))=bend 0 r/2 by
    unfold bend
    rw [show 12+8*(r-1)=denom 0 r * 2 by unfold denom;ring]
    rw [div_mul_eq_div_div],edge]
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 1+q/2),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q*(1+q/2)),
    mul_nonneg (mul_nonneg hp hq.le) h2]

private theorem peak_poly (hr : 1 ≤ r) :
    0 ≤ (291/200*(1+2*r)^4-weight (1+2*r)/4-96*r^3)*(12+8*(r-1))+288*r^2*(r-1)^2 := by
  unfold weight
  by_cases hit1 : r ≤ 5/4
  · have hl : 0 ≤ r-1 := by linarith
    have hu : 0 ≤ 5/4-r := by linarith
    have hp : 0 ≤ (112416*(5/4-r)^5 + (r-1)*(476560*(5/4-r)^4 + (r-1)*(762640*(5/4-r)^3 +
        (r-1)*(567880*(5/4-r)^2 + (r-1)*(196230*(5/4-r)^1 + (r-1)*(27087))))))/(25/16) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : r ≤ 3/2
  · have hl : 0 ≤ r-5/4 := by linarith
    have hu : 0 ≤ 3/2-r := by linarith
    have hp : 0 ≤ (27087*(3/2-r)^5 + (r-5/4)*(74640*(3/2-r)^4 + (r-5/4)*(81520*(3/2-r)^3 +
        (r-5/4)*(102080*(3/2-r)^2 + (r-5/4)*(128160*(3/2-r)^1 + (r-5/4)*(60288))))))/(25/16) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : r ≤ 2
  · have hl : 0 ≤ r-3/2 := by linarith
    have hu : 0 ≤ 2-r := by linarith
    have hp : 0 ≤ (1884*(2-r)^5 + (r-3/2)*(20250*(2-r)^4 + (r-3/2)*(86200*(2-r)^3 + (r-3/2)*(170600*(2-r)^2
        + (r-3/2)*(157500*(2-r)^1 + (r-3/2)*(54975))))))/(25/16) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ r-2 := by linarith
  have hp : 0 ≤ (2*(r-2)*(4*(r-2)*(2*(r-2)*((r-2)*(482*(r-2) + 4525) + 15175) + 45175) + 117375) +
      54975)/50 := by positivity
  convert! hp using 1
  ring

theorem edge_bound (hq : 0 < q) (hu : q ≤ 1) (hr : 1 ≤ r) :
    96*r^2*edge q r+weight (1+2*r)/4 ≤ 291/200*(1+2*r)^4 := by
  have h0 := peak_poly hr
  have hd : 0 < 12+8*(r-1) := by linarith
  have h1 := (edge_large hq hu hr)
  rw [le_sub_comm,div_le_iff₀ hd] at h1
  apply le_of_mul_le_mul_right _ hd
  linarith only [h0,mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

theorem edge_exact (hq : 0 < q) (hr : 0 ≤ r) :
    |1-(1+2*r)|^(q+2)-(curve hq zero_lt_one).herm (1+2*r) =
      factor q*(96*r^2*peak q r) := by
  rw [abs_of_nonpos (by linarith : 1-(1+2*r) ≤ 0),show -(1-(1+2*r))=2*r by ring,
    mul_rpow (by norm_num) hr]
  simp only [Jet.herm,basis,Jet.mean,Jet.first,Jet.second,Jet.thirdCoeff,curve,one_mul,
    sub_self,sub_neg_eq_add,one_add_one_eq_two,zero_rpow (by positivity : q+2 ≠ 0),
    zero_rpow (by positivity : q+1 ≠ 0)]
  rw [rpow_add (by norm_num : (0:ℝ)<2) q 2,
    rpow_add_of_nonneg hr hq.le (by norm_num : (0:ℝ) ≤ 2),
    rpow_add_one (by norm_num : (2:ℝ) ≠ 0),rpow_two,rpow_two]
  unfold factor peak
  field_simp
  ring

end EK.Slice
