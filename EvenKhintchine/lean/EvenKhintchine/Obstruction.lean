import EvenKhintchine.RateLimit

noncomputable section
namespace EK.Transition
open Filter Topology Set Real

/-- A sequence of purported violations as both the coefficient and reciprocal
dimension tend to zero. Only the even active length is called m. -/
structure Failures where
  U : Ultrafilter ℕ
  m : ℕ → ℕ
  x : ∀ i, Config (m i)
  p : ℕ → ℝ
  c : ℕ → ℝ
  long : Tendsto m (U : Filter ℕ) atTop
  small : Tendsto c (U : Filter ℕ) (𝓝 0)
  parity : ∀ i, Even (m i)
  pos : ∀ i, 0 < m i
  beats : ∀ i, Beats (x i) (c i) (p i)

namespace Failures
variable (s : Failures)

abbrev L : Filter ℕ := (s.U : Filter ℕ)
def n (i : ℕ) := s.m i + 1
def X (i : ℕ) := (s.x i).full
def lam (i : ℕ) := rate (s.n i) (s.p i)
def lamE (i : ℕ) := rate (s.m i) (s.p i)
def K (i : ℕ) := waveCost (s.X i).d
def Q (i : ℕ) := (s.X i).C
def Y (i : ℕ) := (s.X i).excess 0 (s.p i)
def score (i : ℕ) := (s.X i).score (s.p i)
def base (i : ℕ) := (dropped (s.m i) 1).score (s.p i)

theorem long_n : Tendsto s.n s.L atTop := add_top s.long 1
theorem closed : ∀ᶠ i in s.L, s.p i ∈ Icc (2:ℝ) 3 := Eventually.of_forall fun i => (s.beats i).closed
theorem even : ∀ᶠ i in s.L, Even (s.m i) := Eventually.of_forall s.parity
theorem odd : ∀ᶠ i in s.L, Odd (s.n i) := by
  refine Eventually.of_forall fun i => ?_
  obtain ⟨k,hk⟩ := s.parity i
  exact ⟨k, by unfold n;omega⟩
theorem lam_one (i : ℕ) : 1 ≤ s.lam i := (rate_bounds (Nat.succ_pos _) (s.beats i).closed).1
theorem Q_nn (i : ℕ) : 0 ≤ s.Q i := ((s.X i).w_nn).trans (s.x i).wC

theorem Q_bounded : ∃ B : ℝ, ∀ᶠ i in s.L, s.Q i ≤ B := by
  let T := 2*major + 1
  refine ⟨320000*(T+1),?_⟩
  have hh := drop_score_limit s.long s.even (by decide : 2 ≤ 2) s.closed
  filter_upwards [hh.eventually_le_const zero_lt_one,
    s.small.eventually_le_const (by norm_num : (0:ℝ)<1/10000000),
    s.long.eventually (eventually_ge_atTop 4)] with i hd hc hm
  have h := s.beats i
  have hh' : (dropped (s.m i) 2).score (s.p i) ≤ T := by
    unfold T;push_cast at hd
    linarith only [hd,(abs_le.mp (A_abs h.closed)).2]
  have ht : s.Q i/160000 ≤ (dropped (s.m i) 2).score (s.p i)+4*s.c i*(s.x i).G :=
    h.control hm (s.parity i)
  have hg : (s.x i).G ≤ 4*s.Q i+8 := (s.x i).GC (s.pos i)
  linarith only [ht,hh',mul_le_mul hc hg (s.x i).G_nn (by norm_num),s.Q_nn i]

theorem w_bounded : ∃ B : ℝ, ∀ᶠ i in s.L, (s.X i).w ≤ B := by
  obtain ⟨B,hB⟩ := s.Q_bounded
  exact ⟨B,hB.mono fun i h => (s.x i).wC.trans h⟩

theorem F_small : Tendsto (fun i => s.c i * (s.x i).F) s.L (𝓝 0) := by
  obtain ⟨B,hB⟩ := s.Q_bounded
  apply negligible_mul (B:=2*B) s.small
  filter_upwards [hB] with i hi
  rw [abs_of_nonneg (s.x i).F_nn]
  exact (s.x i).FC.trans (mul_le_mul_of_nonneg_left hi (by norm_num))

theorem G_small : Tendsto (fun i => s.c i * (s.x i).G) s.L (𝓝 0) := by
  obtain ⟨B,hB⟩ := s.Q_bounded
  apply negligible_mul (B:=4*B+8) s.small
  filter_upwards [hB] with i hi
  rw [abs_of_nonneg (s.x i).G_nn]
  exact ((s.x i).GC (s.pos i)).trans (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num)) le_rfl)

theorem Y_approx : Tendsto (fun i => s.Y i-area*moving (s.X i).d (s.p i)) s.L (𝓝 0) := by
  obtain ⟨B,hB⟩ := s.w_bounded
  exact profile_limit s.long_n s.odd s.closed (Eventually.of_forall fun _ => rfl) hB

theorem Y_lower : ∀ᶠ i in s.L,
    area*(s.K i/48) + (s.Y i - area*moving (s.X i).d (s.p i)) ≤ s.Y i := by
  filter_upwards [s.closed] with i hi
  have h : s.K i/48 ≤ moving (s.X i).d (s.p i) := (peakSum _ hi).2.1
  linarith only [mul_le_mul_of_nonneg_left h area_pos.le]

theorem pad_le (i : ℕ) : s.score i ≤ s.base i + s.c i * (s.x i).G :=
  ((s.beats i).score_pad (s.pos i)).le

theorem diag_le (i : ℕ) :
    s.score i ≤ s.lam i * jumpRay (s.n i) (s.p i) + s.c i*(s.x i).F :=
  (s.beats i).score_full.le

theorem score_eq (i : ℕ) : s.score i = (s.X i).H (s.p i) + s.lam i * s.Y i := rfl

theorem coarse_lower :
    ∃ e : ℕ → ℝ, Tendsto e s.L (𝓝 0) ∧
      ∀ᶠ i in s.L, (s.X i).H (s.p i) - e i ≤ s.score i := by
  obtain ⟨B,hB⟩ := s.w_bounded
  refine ⟨fun i => allowance*B/√(s.n i),(scale_top s.long_n).const_div_atTop _,?_⟩
  filter_upwards [hB,big_length s.long_n hB,s.closed] with i hi hm hp
  have hh : -(allowance*(s.X i).w/(s.n i:ℝ)) ≤ s.Y i :=
    (s.X i).coarse hm hp (by decide)
  have hw := (s.X i).w_nn
  have hs : 0 < √(s.n i) := by unfold n;positivity
  have ha := rate_bounds (show 0 < s.n i by unfold n;omega) hp
  have ht : s.lam i * (allowance*(s.X i).w/(s.n i:ℝ)) ≤ allowance*B/√(s.n i) := by
    have hb := allowance_pos
    refine (mul_le_mul ha.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi hb.le) (by positivity)) (by positivity) hs.le).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by unfold n;positivity) hs]
    rw [mul_right_comm,← sq,sq_sqrt (by positivity),mul_comm]
  have hg := mul_le_mul_of_nonneg_left hh (zero_le_one.trans (s.lam_one i))
  rw [s.score_eq]
  linarith only [hg,ht]

/-- Three scalar limits extracted simultaneously along the same filter. -/
structure Limits where
  r : ℝ
  D : ℝ
  W : ℝ
  range : r ∈ Icc (2:ℝ) 3
  dpos : 0 ≤ D
  wpos : 0 ≤ W
  pt : Tendsto s.p s.L (𝓝 r)
  qt : Tendsto s.Q s.L (𝓝 D)
  kt : Tendsto s.K s.L (𝓝 W)

theorem limits : Nonempty s.Limits := by
  obtain ⟨B,hB⟩ := s.Q_bounded
  obtain ⟨r,hr,hp⟩ := ultra_limit s.U isCompact_Icc s.closed
  obtain ⟨D,hD,hq⟩ := ultra_limit s.U isCompact_Icc
    (show ∀ᶠ i in s.L, s.Q i ∈ Icc 0 B from hB.mono fun i h => ⟨s.Q_nn _,h⟩)
  obtain ⟨W,hW,hk⟩ := ultra_limit s.U isCompact_Icc
    (show ∀ᶠ i in s.L, s.K i ∈ Icc 0 1 from Eventually.of_forall fun i => wave_range _)
  exact ⟨⟨r,D,W,hr,hD.1,hW.1,hp,hq,hk⟩⟩
end Failures
end EK.Transition
