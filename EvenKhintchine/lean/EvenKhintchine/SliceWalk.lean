import EvenKhintchine.SliceBudget

noncomputable section
namespace EK.Slice
open Finset Cube Lattice Real

variable {n : ℕ} {k : ℝ}

theorem abs_walk (s : Signs n) : |walk s| ≤ (n:ℝ) := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp [sign,apply_ite abs]

theorem mass_vanish (hk : n < k) : mass n k = 0 := by
  have h (s : Signs n) : walk s ≠ k :=
    ((le_abs_self _).trans_lt ((abs_walk s).trans_lt hk)).ne
  simp [mass,expect,spike,h,avg]

theorem intensity_vanish (hn : 3 ≤ n) (hk : (n:ℝ)-2 < k) : intensity n k = 0 := by
  have he : ((n-2:ℕ):ℝ) < k := by rwa [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  rw [intensity,mass_vanish he,zero_div]

theorem attainable (j : ℕ) : ∃ z : Signs (2*j+1), walk z=1 := by
  induction j with
  | zero =>
    exact ⟨fun _ => true,by simp [walk,sign]⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega]
    exact ⟨Fin.cons true (Fin.cons false z),by rw [walk_step,walk_step,hz];norm_num [sign]⟩

theorem mass_central (ho : Odd n) : 0 < mass n 1 := by
  obtain ⟨j,rfl⟩ := ho
  refine (mass_nn _ _).lt_of_ne (fun h => ?_)
  obtain ⟨s,hs⟩ := attainable j
  have hh := avg_zero (f:=fun t : Signs (2*j+1) => spike 1 (walk t))
    (fun _ => by unfold spike;split <;> norm_num) h.symm s
  simp [spike,hs] at hh

theorem intensity_pos (hn : 3 ≤ n) (ho : Odd n) : 0 < intensity n 1 := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm : Odd (n-2) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-1,by omega⟩
  exact div_pos (mass_central hm) (by linarith)

theorem mass_ratio (hn : 0 < n) (k : ℝ) :
    ((n:ℝ)-k)*mass n k=(n+k+2)*mass n (k+2) := by
  have h : mass n k-coefficient n k 1=mass n (k+2)+coefficient n (k+2) 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold mass coefficient
    rw [← expect_step m (spike k),← expect_step m (spike (k+2))]
    rw [show m.succ-1=m by omega]
    simp only [expect,← avg_sub,← avg_add]
    apply avg_congr
    intro z
    let x := walk z
    change smooth (spike k) x-delta (spike k) x =
      smooth (spike (k+2)) x+delta (spike (k+2)) x
    have he : spike k (-1+x)=spike (k+2) (1+x) := by
      simp only [spike,show -1+x=k ↔ 1+x=k+2 by constructor <;> intro <;> linarith]
    unfold smooth delta
    rw [he];ring
  linarith only [coeff_first hn k,coeff_first hn (k+2),congrArg ((n:ℝ)*·) h]

theorem intensity_step (hn : 3 ≤ n) (hk : 1 ≤ k) :
    intensity n (k+2) = intensity n k * stepRatio n k := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h := mass_ratio (by omega : 0 < n-2) k
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] at h
  unfold intensity stepRatio
  have h0 : 0 < (n:ℝ)-2 := by linarith
  have h1 : 0 < (n:ℝ)+k := by linarith
  field_simp
  linarith only [h]

theorem initial_nn (hn : 7 ≤ n) (ho : Odd n) {w : Fin n → ℝ} (hw : Normal w) :
    0 ≤ initial n (1-sums w 3) (1-sums w 4) := by
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hi := intensity_pos (by omega : 3 ≤ n) ho
  have ht := core0_law (by omega : 6 ≤ n) hw
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2*intensity n 1*((n:ℝ)-4) by
    exact mul_pos (by positivity) (by linarith))
  have hh : 0 ≤ ((n:ℝ)-4)*weighted w 1 0 :=
    mul_nonneg (by linarith) (weighted_nn w 1 0)
  unfold core0 at ht
  unfold initial
  linarith only [ht,hh]

end EK.Slice
