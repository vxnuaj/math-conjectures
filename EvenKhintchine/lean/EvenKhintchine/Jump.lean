import EvenKhintchine.Profile

noncomputable section
namespace EK.Transition
open Real Filter Topology Set Finset
variable {m : ℕ} {p : ℝ}

def blank (m : ℕ) : Pattern m := ⟨fun _ => 0,0,by simp [mass]⟩

theorem blank_w (m : ℕ) : (blank m).w = 0 := by simp [Pattern.w,blank,mass]

theorem blank_P (m : ℕ) : (blank m).P = signed m := by
  ext u; simp [Pattern.P,blank,signed]

theorem blank_cost (m : ℕ) : waveCost (blank m).d = 1 := by
  have h : kernel 0 = 1 := by
    have hf : ⌊((0:ℝ)+1)/2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    norm_num [kernel,hf]
  simp [waveCost,blank,value,h]

theorem blank_excess (m : ℕ) (h : 2 ≤ p) : (blank m).excess 0 p = jumpRay m p := by
  rw [Pattern.excess,blank_P,jump_outer m h]

theorem jump_lip (hm : 0 < m) {q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    |jumpRay m p - jumpRay m q| ≤ |p-q| * (2*budget) := by
  rw [jump_outer m hp,jump_outer m hq,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [(packed_unit hm).outer_lip 0 hp hq,
    (packed_signed hm).outer_lip 0 hp hq])

theorem jump_bound (hm : 0 < m) (hp : 2 ≤ p) :
    |jumpRay m p| ≤ 2*budget := by
  rw [jump_outer m hp]
  exact (abs_sub _ _).trans (by
    linarith only [(packed_unit hm).outer_le 0 hp,(packed_signed hm).outer_le 0 hp])

def floorJump := Minor.wt 3 (center 0)*area
theorem floorJump_pos : 0 < floorJump := by
  have h : 0 < center 0 := by linarith [center_ge 0]
  exact mul_pos (rpow_pos_of_pos h _) area_pos

variable {ι : Type*} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ}

theorem jump_limit (hn : Tendsto n L atTop) (ho : ∀ᶠ i in L, Odd (n i))
    (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) (ht : Tendsto r L (𝓝 3)) :
    Tendsto (fun i => jumpRay (n i) (r i)) L (𝓝 (area/48)) := by
  have hh := profile_limit (a:=fun i => blank (n i)) hn ho hp (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => (blank_w _).le)
  have hs : Tendsto (fun i => moving (blank (n i)).d (r i)) L (𝓝 (1/48)) := by
    refine by_error (tendsto_const_nhds (x:=(1/48:ℝ))) ?_
    refine negligible (g:=fun i => (3-r i)/3) ?_ (by simpa using (ht.const_sub 3).div_const 3)
    filter_upwards [hp] with i hi
    obtain ⟨_,h1,h2⟩ := peakSum (blank (n i)).d hi
    rw [blank_cost] at h1 h2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  rw [show area/48 = area * (1/48) by ring]
  apply by_error (hs.const_mul area)
  apply hh.congr'
  filter_upwards [hp] with i hi
  rw [blank_excess _ hi.1]

theorem jump_lower (hn : Tendsto n L atTop) (ho : ∀ᶠ i in L, Odd (n i)) :
    ∀ᶠ i in L, ∀ p ∈ Icc (2:ℝ) 3, floorJump ≤ jumpRay (n i) p := by
  have hw : 0 < Minor.wt 3 (center 0) := rpow_pos_of_pos (by linarith [center_ge 0]) _
  have he : Tendsto (fun i => J (n i)*(Minor.wt 3 (center 0)*2) - 8/√(n i)*drift)
      L (𝓝 (floorJump*2)) := by
    convert! ((J_limit.comp hn).mul_const (Minor.wt 3 (center 0)*2)).sub
      (((scale_top hn).const_div_atTop 8).mul_const drift) using 2
    unfold floorJump;ring
  filter_upwards [hn.eventually (eventually_gt_atTop 0),ho,(J_limit.comp hn).eventually
    (lt_mem_nhds area_pos), he.eventually (le_mem_nhds
      (show floorJump < floorJump*2 by linarith [floorJump_pos]))] with i hi h0 hJ hi' p hp
  have hq : Minor.wt 3 (center 0) ≤ Minor.wt p (center 0) :=
    rpow_le_rpow_of_exponent_le (center_ge 0) (by linarith [hp.2])
  have hh := jumpCell_error hi hp 0
  rw [phase_odd h0,zero_add,pow_one,show (1:ℝ) - -1=2 by norm_num] at hh
  change floorJump ≤ J (n i)*(Minor.wt 3 (center 0)*2) - 8/√(n i)*drift at hi'
  change 0 < J (n i) at hJ
  exact le_trans (by linarith only [hi',(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hq hJ.le])
    (jump_ge _ hp.1)
end EK.Transition
