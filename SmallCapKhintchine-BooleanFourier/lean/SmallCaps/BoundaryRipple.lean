import SmallCaps.BoundaryResonance

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def twinRoot := (1/2:ℝ)^((4:ℝ)⁻¹)
def rippleLow (s : ℝ) := 2*twinRoot*s*(s^4/(s^4+6))
def rippleHigh (s : ℝ) := (2*s^4+6)/(2*leverage ⌊twinRoot*s⌋₊)

theorem twinRoot_pos : 0 < twinRoot := by unfold twinRoot; positivity

theorem twinRoot_four : twinRoot^4=1/2 := by
  simpa [twinRoot] using rpow_inv_natCast_pow (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (4:ℕ) ≠ 0 by decide)

theorem ripple_four (s : ℝ) :
    rippleLow s^4*(s^4+6) ≤ 8*s^8 := by
  rw [rippleLow,mul_pow,mul_pow,mul_pow,twinRoot_four,div_pow]
  have he := pow_le_pow_left₀ (show 0 ≤ s^4 by positivity)
    (show s^4 ≤ s^4+6 by linarith) 3
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ s^8 by positivity)]

theorem Pattern.ripple (hp : Pattern β w) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hm : r ≤ |H β-s^4|) (hb : H β*r ≤ (s^4+6)*|H β-s^4|) :
    rippleLow s*r ≤ |H β^2-s^8| *moment w/|linearTerm β w| := by
  have hn := hp.pos
  have hu := moment_positive w
  have ht := twinRoot_pos
  have hz : 0 ≤ rippleLow s := by unfold rippleLow; positivity
  have h1 : H β*r^4 ≤ (s^4+6)*|H β-s^4|^4 := by
    rw [pow_succ' r 3,pow_succ' |H β-s^4| 3,← mul_assoc,← mul_assoc]
    exact mul_le_mul hb (pow_le_pow_left₀ hr hm 3) (by positivity) (by positivity)
  have h2 : rippleLow s^4*(H β*r^4) ≤ 8*s^8*|H β-s^4|^4 := calc
    _ ≤ rippleLow s^4*((s^4+6)*|H β-s^4|^4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ripple_four s) (by positivity)
  have he : 16*H β^2*s^8 ≤ (H β+s^4)^4 := by
    have hl : 4*H β*s^4 ≤ (H β+s^4)^2 := by linarith only [sq_nonneg (H β-s^4)]
    linarith only [pow_le_pow_left₀ (by positivity) hl 2]
  have hh : 2*(rippleLow s*r)^4*H β^3 ≤ |H β^2-s^8|^4 := by
    rw [show H β^2-s^8=(H β-s^4)*(H β+s^4) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ H β+s^4),mul_pow |H β-s^4|]
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (H β)),
      mul_le_mul_of_nonneg_left he (show 0 ≤ |H β-s^4|^4 by positivity)]
  rw [le_div_iff₀ (zero_lt_one.trans_le hp.force)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow (rippleLow s*r),mul_pow |H β^2-s^8|,Even.pow_abs (by decide : Even (4:ℕ))]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ moment w^4 by positivity),
    mul_le_mul_of_nonneg_left (linear_even β w) (show 0 ≤ (rippleLow s*r)^4 by positivity)]

theorem boundary_residue_lo (hs : 0 ≤ s) (hc : 4/3 ≤ rippleLow s) :
    4/3*s^4+(rippleLow s-4/3)*residueH (s^4) ≤ boundary false (s^8) := by
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,β,w,hp,rfl⟩
  have hd := nearest_min (s^4) β
  have hr : 0 ≤ residueH (s^4) := abs_nonneg _
  simp only [tariff,Bool.false_eq_true,if_false]
  rcases le_total (H β) (s^4) with h|h
  · have ht := hp.ripple hs (abs_nonneg (H β-s^4)) le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [h]) (abs_nonneg _))
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd ht
    linarith only [ht,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hc)]
  have hb : H β*residueH (s^4) ≤ (s^4+6)*|H β-s^4| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ s^4 by positivity),
      mul_le_mul_of_nonneg_left (residue_le (s^4)) (sub_nonneg.mpr h)]
  linarith only [hp.ripple hs hr hd hb,h,hr]


theorem boundary_residue_hi (hs : 0 ≤ s) (hk : 2 ≤ ⌊twinRoot*s⌋₊) :
    boundary false (s^8) ≤ 4/3*s^4+(rippleHigh s+4/3)*residueH (s^4) := by
  let k := ⌊twinRoot*s⌋₊
  have ht := twinRoot_pos
  have hh : 2*charge k ≤ s^4 := by
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
      (Nat.floor_le (show 0 ≤ twinRoot*s by positivity)) 4
    rw [mul_pow,twinRoot_four] at hc
    rw [charge]
    linarith only [hc,sq_nonneg (k:ℝ)]
  apply (twin_bound hk hh (s^8)).trans
  have hm := residue_le (s^4)
  have hd : nearestH (s^4)-s^4 ≤ residueH (s^4) := le_abs_self _
  have he : |nearestH (s^4)^2-s^8| ≤ residueH (s^4)*(2*s^4+6) := by
    rw [show nearestH (s^4)^2-s^8=(nearestH (s^4)-s^4)*(nearestH (s^4)+s^4) by ring,
      abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hz := abs_le.mp hm
    apply abs_le.mpr
    constructor <;> linarith only [hz.1,hz.2,show 0 ≤ s^4 by positivity]
  have hl : 0 < leverage k := by linarith only [(lever_bounds hk).2]
  have hf := div_le_div_of_nonneg_right he (show 0 ≤ 2*leverage k by positivity)
  rw [mul_div_assoc] at hf
  unfold rippleHigh
  change _ ≤ 4/3*s^4+((2*s^4+6)/(2*leverage k)+4/3)*residueH (s^4)
  linarith only [hd,hf]

end SmallCaps.Grid

