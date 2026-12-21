import SmallCaps.BoundaryPair

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem duo_abs (k : ℕ) (x : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    unitRow (pair k x) a (duo k x)=
      fun i => |unitRow (pair k x) a (duo k x) i| := by
  ext i
  apply (abs_of_nonneg _).symm
  apply mul_nonneg (show 0 ≤ radius (pair k x) a by unfold radius; positivity)
  rw [addRow,coeffs,pair,duo]
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; positivity
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ,Fin.cons_zero,pick,orient]
      split
      · positivity
      have hh : a/√2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        exact hu.trans (one_le_sqrt.mpr (by norm_num))
      push_cast
      rw [← mul_div_assoc,mul_neg_one,neg_div]
      linarith only [hh]
    | succ i => simp

structure AtWalk (o : Bool) (xₙ : ι → ℝ) (kₙ : ι → ℕ) (F : Filter ι) : Prop where
  top : Tendsto xₙ F atTop
  parity : ∀ᶠ i in F, QI.parity o (kₙ i)
  near : Tendsto (fun i => xₙ i-kₙ i) F (𝓝 0)

theorem AtWalk.mono {G : Filter ι} (h : AtWalk o xₙ kₙ F) (hu : G ≤ F) :
    AtWalk o xₙ kₙ G := ⟨h.top.mono_left hu,h.parity.filter_mono hu,h.near.mono_left hu⟩

theorem AtWalk.grow (h : AtWalk o xₙ kₙ F) : Tendsto kₙ F atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [h.top.eventually (eventually_ge_atTop ((k:ℝ)+1)),
    h.near.eventually_le_const zero_lt_one] with i hi hu
  have ht : (k:ℝ) ≤ kₙ i := by linarith only [hi,hu]
  exact_mod_cast ht

theorem AtWalk.ratio (h : AtWalk o xₙ kₙ F) :
    Tendsto (fun i => (kₙ i:ℝ)/xₙ i) F (𝓝 1) := by
  have hh := (h.near.div_atTop h.top).const_sub 1
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with i hi
  rw [sub_div,div_self hi.ne',sub_sub_cancel]

theorem AtWalk.step (h : AtWalk o xₙ kₙ F) :
    Tendsto (fun i => stepSq (xₙ i-kₙ i)) F (𝓝 0) := by
  simpa only [stepSq,neg_zero,zero_div,max_self] using
    (h.near.div_const 2).max (h.near.neg.div_const 4)

def tiltSq (x : ℝ) (k : ℕ) :=
  stepSq (x-k)*((1/2-1/x)/ -driftRate (x-k))

def tieEq (x : ℝ) (k : ℕ) (u : ℝ) :=
  tiltSq x k*u^2+2*((1-2*stepSq (x-k)/x)/2)*u+ -(k:ℝ)/x=0

theorem AtWalk.root (h : AtWalk o xₙ kₙ F) :
    ∃ uₙ : ι → ℝ, Tendsto uₙ F (𝓝 1) ∧ ∀ᶠ i in F, tieEq (xₙ i) (kₙ i) (uₙ i) := by
  have ht : Tendsto (fun i => tiltSq (xₙ i) (kₙ i)) F (𝓝 0) := by
    apply vanishes_bounded h.step (b:=1)
    filter_upwards [h.top.eventually (eventually_ge_atTop 1)] with i hi
    have hx := zero_lt_one.trans_le hi
    rw [abs_div,abs_neg,div_le_iff₀ (by linarith only [rate_abs (xₙ i-kₙ i)]),one_mul]
    apply le_trans _ (rate_abs _)
    have hh := one_div_le_one_div_of_le zero_lt_one hi
    exact abs_le.mpr ⟨by linarith only [hh], by linarith only [show 0 ≤ 1/xₙ i by positivity]⟩
  have hb := (((h.step.const_mul 2).div_atTop h.top).const_sub 1).div_const 2
  have hr := h.ratio.neg
  simp only [sub_zero] at hb
  obtain ⟨U,hU,he⟩ := root_branch ht hb hr (by norm_num)
  norm_num at hU
  refine ⟨U,hU,?_⟩
  filter_upwards [he] with i hi
  rw [tieEq,neg_div]
  exact hi

theorem tied_four (hx : 0 < x) (hk : 2 ≤ k) (hu : tieEq x k u)
    (ha : a^2=stepSq (x-k)*u) :
    x*fourth (unitRow (pair k (x-k)) a (duo k (x-k))) = 1 := by
  let β := pair k (x-k)
  let w := duo k (x-k)
  have ht : fourth (unitRow β a w)=radius β a^4*fourth (addRow β a w) := by
    simp only [unitRow,fourth,mul_pow,← mul_sum]
  change x*fourth (unitRow β a w) = 1
  rw [ht,show 4=2*2 by rfl,pow_mul,radius_sq]
  unfold β w
  rw [duo_four,pair_size hk,show a^4=(a^2)^2 by ring,ha]
  have hs := stepShift (x-k)
  have hl : 0 < k := by omega
  have hp := stepSq_nn (x-k)
  have hq : 0 < (k:ℝ)+stepSq (x-k)*u := by rw [← ha]; positivity
  have hg : driftRate (x-k)≠0 := abs_pos.mp (by linarith only [rate_abs (x-k)])
  have he := hu
  rw [tieEq,tiltSq] at he
  field_simp at he ⊢
  linarith only [congrArg (fun y => stepSq (x-k)*y) he,
    congrArg (fun y => (k:ℝ)*y) hs,congrArg (fun y => stepSq (x-k)*u*y) hs]

end SmallCaps.Grid

