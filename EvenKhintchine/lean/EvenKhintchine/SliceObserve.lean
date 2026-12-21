import EvenKhintchine.SliceCentral
import EvenKhintchine.SliceRegion

noncomputable section
namespace EK.Slice
open Real Lattice Cube

variable {n : ℕ} {w : Fin n → ℝ} {q k s : ℝ}

def observe (w : Fin n → ℝ) (k : ℝ) (f : ℝ → ℝ) :=
  avg (fun z => spike k (walk z)*f (value w z))

def mark (w : Fin n → ℝ) (k : ℝ) (f : ℝ → ℝ) :=
  observe w k (fun y => weight y*f y)

theorem observe_mono (w : Fin n → ℝ) (k : ℝ) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) :
    observe w k f ≤ observe w k g := by
  apply avg_mono
  intro z
  exact mul_le_mul_of_nonneg_left (h _) (by unfold spike;split <;> norm_num)

theorem observe_herm (w : Fin n → ℝ) (k : ℝ) {b : ℝ} (r : Jet b) :
    observe w k r.herm =
      r.mean*mass n k+r.first*mixed (spike k) w 1+
      r.second*(mixed (spike k) w 2-mass n k)+
      r.thirdCoeff*(mixed (spike k) w 3-mixed (spike k) w 1) := by
  simp only [observe,mixed,mass,expect,← avg_sub,← avg_mul,← avg_add]
  apply avg_congr
  intro z
  unfold Jet.herm basis
  ring

theorem observe_error (w : Fin n → ℝ) (k : ℝ) (f g : ℝ → ℝ) (c : ℝ) :
    observe w k (fun y => f y+c*weight y*g y) = observe w k f+c*mark w k g := by
  simp only [mark,observe,← avg_mul,← avg_add]
  apply avg_congr
  intro z
  ring

theorem mark_mix (w : Fin n → ℝ) (k q : ℝ) (l : Bool) :
    mark w k (poly l q) =
      mix q (mark w k (lowerPoly l)) (mark w k (upperPoly l)) := by
  simp only [poly,mark,observe,mix,← avg_mul,← avg_add]
  apply avg_congr
  intro z
  ring

theorem observe_first (hw : Normal w) (k : ℝ) :
    mixed (spike k) w 1 = coefficient n k 1 := by
  rw [mixed1 _ (spectrum n k),power1,hw.1,mul_one]

theorem value_compare (hn : 6 ≤ n) (hw : Normal w)
    {v : Fin n → ℝ} (hv : Normal v) (hv3 : sums v 3=1)
    (hv1 : ∀ z, value v z=1 ∨ value v z= -1)
    (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s) (ht : s ≤ 1)
    (hk : 0 ≤ k) (g : ℝ → ℝ)
    (hm : ∀ y, |1-s*y|^(q+2) ≤ (curve hq hs).herm y + factor q*s^4*weight y*g y) :
    observe w k (fun y => |1-s*y|^(q+2)) +
        2*factor q*s^3*intensity n k*(4*k*(1-sums w 3)) ≤
      observe v k (fun y => |1-s*y|^(q+2))+factor q*s^4*mark w k g := by
  let r := curve hq hs
  have hg : observe v k (fun y => |1-s*y|^(q+2)) = observe v k r.herm := by
    obtain ⟨h1,h2,_,_⟩ := r.zeroes 0
    apply avg_congr
    intro z
    dsimp only
    rcases hv1 z with he|he
    · rw [he,abs_of_nonneg (by linarith : 0 ≤ 1-s*1)]
      exact congrArg (spike k (walk z)*·) (sub_eq_zero.mp (show r.f 1-r.herm 1=0 from h2))
    · rw [he,abs_of_nonneg (by linarith : 0 ≤ 1-s*(-1))]
      exact congrArg (spike k (walk z)*·) (sub_eq_zero.mp (show r.f (-1)-r.herm (-1)=0 from h1))
  have ha := observe_mono w k hm
  rw [observe_error,observe_herm,quadratic hw,skewness hn hw,observe_first hw] at ha
  rw [hg,observe_herm,quadratic hv,skewness hn hv,observe_first hv,hv3]
  have hl : 0 ≤ 1-sums w 3 := by
    exact hw.region.nn.1
  have h0 := intensity_nn (by omega : 3 ≤ n) k
  unfold r
  linarith only [ha,mul_le_mul_of_nonneg_right (curve_coeff hq hu hs ht)
    (by positivity : 0 ≤ k*intensity n k*(1-sums w 3))]

end EK.Slice
