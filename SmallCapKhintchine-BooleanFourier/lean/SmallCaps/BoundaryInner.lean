import SmallCaps.BoundaryContinuity
import SmallCaps.MassGlobal

/-! The quantifiers in the uniform law and its innermost transitions.
Relative inequalities make sense even on sequences of exact contacts. -/
noncomputable section
namespace SmallCaps.Grid
open Real Filter Topology
variable {x a b c d : ℝ} {o : Bool} {k : ℕ}

theorem Estimate.widen (he : Estimate o x a d) (hn : 0 ≤ a) (hc : d ≤ c) :
    Estimate o x a c := by
  obtain ⟨z,hz,hu⟩ := he.2
  exact ⟨fun y hy => (mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) hn).trans (he.1 y hy),
    z,hz,hu.trans (mul_le_mul_of_nonneg_right (add_le_add_right hc 1) hn)⟩

theorem Estimate.adjust (he : Estimate o x a d) (hd : 0 < d) (hd' : d ≤ 1)
    (hb : 0 ≤ b) (hl : (1-d)*b ≤ a) (hu : a ≤ (1+d)*b) :
    Estimate o x b (4*d) := by
  have hm : 1-4*d ≤ (1-d)*(1-d) := by nlinarith only [hd,sq_nonneg d]
  have ht : (1+d)*(1+d) ≤ 1+4*d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd')]
  constructor
  · intro y hy
    apply le_trans _ (he.1 y hy)
    exact (mul_le_mul_of_nonneg_right hm hb).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'))
  obtain ⟨z,hz,hc⟩ := he.2
  refine ⟨z,hz,hc.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+d)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht hb

def innerLaw (o : Bool) (x : ℝ) (k : ℕ) :=
  min (tiedCost o x (x-k)) (centerCost o)

theorem fixed_center {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    {xₙ : ι → ℝ} {kₙ : ι → ℕ} (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, QI.parity o (kₙ i))
    (hb : Tendsto (fun i => gain o (xₙ i)*(xₙ i-kₙ i)) F (𝓝 0))
    (hc : 0 < c) : ∀ᶠ i in F, Estimate o (xₙ i) (innerLaw o (xₙ i) (kₙ i)) c := by
  let d := min c 1/4
  have hd : 0 < d := div_pos (lt_min hc zero_lt_one) (by norm_num)
  have hd' : d ≤ 1 := by unfold d; linarith only [min_le_right c 1]
  have hd'' : 4*d ≤ c := by unfold d; linarith only [min_le_left c 1]
  have hu := (hb.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1))
  have he := fixed_near ht hk hu hd hd'
  have hl := boundary_cont o hb
  rw [boundary_center] at hl
  have hp := centerCost_pos o
  have hz := mul_pos hd hp
  filter_upwards [he,ht.eventually (eventually_ge_atTop 0),
    hl.eventually_const_le (by linarith only [hz] : (1-d)*centerCost o < centerCost o),
    hl.eventually_le_const (by linarith only [hz] : centerCost o < (1+d)*centerCost o)]
    with i hi hx hlo hup
  have hs := tied_nn o hx (xₙ i-kₙ i)
  have hN : 0 ≤ innerLaw o (xₙ i) (kₙ i) := le_min hs hp.le
  apply Estimate.widen _ hN hd''
  apply Estimate.adjust hi hd hd' hN
  · rw [innerLaw,nearLaw,mul_min_of_nonneg _ _ (sub_nonneg.mpr hd')]
    exact min_le_min (mul_le_of_le_one_left hs (by linarith only [hd])) hlo
  rw [innerLaw,nearLaw,mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (le_mul_of_one_le_left hs (by linarith only [hd])) hup

theorem nearLaw_nn (o : Bool) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ nearLaw o x k :=
  le_min (tied_nn o hx _) (le_trans (by norm_num) (boundary_floor o _))

theorem nearLaw_zero (o : Bool) (hx : 0 < x) (k : ℕ) :
    nearLaw o x k = 0 ↔ x = k := by
  have hp : 0 < boundary o (gain o x*(x-k)) := lt_of_lt_of_le (by norm_num) (boundary_floor _ _)
  constructor
  · intro he
    by_contra hn
    exact (lt_min (tied_pos o hx (sub_ne_zero.mpr hn)) hp).ne' he
  intro he
  rw [nearLaw,show x-(k:ℝ) = 0 from sub_eq_zero.mpr he]
  have h₀ : tiedCost o x 0 = 0 := by cases o <;> norm_num [tiedCost,stepSq]
  rw [h₀,min_eq_left]
  exact le_trans (by norm_num) (boundary_floor _ _)

theorem evenLaw_zero (hx : 0 < x) (k : ℕ) :
    evenLaw x k = 0 ↔ x = k ∨ x = (k:ℝ)+2 := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : min u v = 0 ↔ u=0 ∨ v=0 := by
    constructor
    · intro he
      exact (min_choice u v).imp (fun e => e.symm.trans he) (fun e => e.symm.trans he)
    rintro (rfl|rfl)
    · exact min_eq_left hv
    exact min_eq_right hu
  rw [evenLaw,h _ _ (nearLaw_nn _ hx.le _) (nearLaw_nn _ hx.le _),
    nearLaw_zero _ hx,nearLaw_zero _ hx]
  push_cast
  rfl

theorem uniform_cells (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, Even k → (k:ℝ) ≤ x → x ≤ (k:ℝ)+2 →
      Estimate true x (nearLaw true x (k+1)) c ∧ Estimate false x (evenLaw x k) c := by
  rw [eventually_atTop]
  by_contra! h
  choose x hx k hk ha hb hn using (fun i : ℕ => h (i:ℝ))
  have ht : Tendsto x atTop atTop :=
    tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ i in atTop, Odd (k i+1) ∧ |x i-((k i+1:ℕ):ℝ)| ≤ 1 :=
    Eventually.of_forall fun i => ⟨(hk i).add_odd odd_one,by
      push_cast
      exact abs_le.mpr ⟨by linarith only [ha i],by linarith only [hb i]⟩⟩
  have h₂ : ∀ᶠ i in atTop, Even (k i) ∧ 0 ≤ x i-k i ∧ x i-k i ≤ 2 :=
    Eventually.of_forall fun i => ⟨hk i,sub_nonneg.mpr (ha i),by linarith only [hb i]⟩
  have hp := lt_min hc zero_lt_one
  have hh := min_le_right c 1
  obtain ⟨i,ho,he⟩ := ((global_odd ht h₁ hp hh).and (global_even ht h₂ hp hh)).exists
  have hu : 0 ≤ x i := le_trans (by positivity) (ha i)
  exact hn i (ho.widen (nearLaw_nn _ hu _) (min_le_left _ _))
    (he.widen (le_min (nearLaw_nn _ hu _) (nearLaw_nn _ hu _)) (min_le_left _ _))

theorem Estimate.exact_contact (he : Estimate o x a (1/2)) :
    optimum o x = 0 ↔ a = 0 := by
  obtain ⟨hl,hu⟩ := he.value
  constructor <;> intro h <;> linarith only [hl,hu,h]

theorem cell_zeros :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, Even k → (k:ℝ) ≤ x → x ≤ (k:ℝ)+2 →
      (optimum true x = 0 ↔ x = (k:ℝ)+1) ∧
      (optimum false x = 0 ↔ x = k ∨ x = (k:ℝ)+2) := by
  filter_upwards [uniform_cells (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 0] with x hg hx
  intro k hk hl hu
  obtain ⟨ho,he⟩ := hg k hk hl hu
  rw [ho.exact_contact,he.exact_contact,nearLaw_zero _ hx,evenLaw_zero hx]
  push_cast
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem residue_nearest (x : ℝ) :
    IsLeast {d : ℝ | ∃ j : ℤ, d = |12*j-x|} (residueH x) := by
  refine ⟨⟨round (x/12),rfl⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [residueH,nearestH,abs_sub_comm,abs_sub_comm _ x,
    show x-12*round (x/12)=12*(x/12-round (x/12)) by ring,
    show x-12*j=12*(x/12-j) by ring,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (round_le (x/12) j) (abs_nonneg _)

theorem twin_coefficient : 2*twinRoot=(2:ℝ)^(3/4:ℝ) := by
  rw [twinRoot,one_div,inv_rpow (by norm_num),← rpow_neg (by norm_num),
    show (3/4:ℝ)=1+(-(4:ℝ)⁻¹) by norm_num,rpow_add (by norm_num),rpow_one]

theorem odd_tie {h : ℝ} {j : ℕ} (he : h^2 = oddCut j) :
    boundary true h = oddLine j h ∧ boundary true h = oddLine (j+1) h := by
  rw [odd_selection,odd_selection,he]
  exact ⟨⟨le_rfl,fun _ hi => (cut_incr hi).le⟩,
    (cut_incr (Nat.lt_succ_self j)).le,fun _ hi => cut_incr.monotone (Nat.le_of_lt_succ hi)⟩

end SmallCaps.Grid
