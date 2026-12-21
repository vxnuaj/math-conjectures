/-
At a lower-three arc ending at a terminal, choose the rank cut immediately
before its head. For the red terminal, two-unit rounding of the original
blue flow produces an integral suffix with the inherited Q2 rows.
-/
import Msverify.K3.Q2.AnchorPrefix
import Msverify.K3.Q2.BlueRows
import Msverify.K3.Q2.Selectors.Data
import Msverify.K3.Core.ChainLemma

namespace Msverify.K3.Q2.RedAnchor

open JointFractional LastAnchor AnchorPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {a : A} {S : Finset V}

/-- No lower-three arc can have its tail at or beyond a destination.
The conclusion includes the red commodity's zero suffix when red ends here. -/
theorem terminal_split (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) {i : Fin 3} (ht : I.terminal i = head a) :
    ∃ S, Split tail head X.undiscountedLower a S ∧
      ∀ e, tail e ∉ S → X.commodity i e = 0 := by
  obtain ⟨rank, hr⟩ := I.dag
  let S := Finset.univ.filter (fun w => rank w < rank (head a))
  obtain ⟨C, _⟩ := Caps.absorbed X hm
  obtain ⟨p, hp⟩ := three_paths I.dag I.terminal_ne_source C.nonneg
    (Endpoint.of_capped X C hq).balance
  refine ⟨S, ⟨?_, by simp [S, hr a], by simp [S], ha, ?_⟩, ?_⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr e).trans (Finset.mem_filter.mp he).2⟩
  · intro e he
    have h3 := Endpoint.lower_three_forces_anchor X C hq he
    have hre := (p i).head_canReach_terminal_of_mem (Endpoint.anchor_used_by_all hp h3 i)
    rw [ht] at hre
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hr e).trans_le (rank_le_of_canReach rank hr hre)⟩
  · intro e he
    classical
    apply X.unreachable
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => he ?_⟩
    rw [ht] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hr e).trans_le (rank_le_of_canReach rank hr h)⟩

def blue (X : K3FractionalFlow tail head I) (e : A) : ℝ :=
  X.commodity 0 e + X.commodity 1 e

/-- Require both blues at the anchor, no other prefix lower and the
original lower on every suffix arc. -/
noncomputable def lower (X : K3FractionalFlow tail head I) (a : A) (S : Finset V) (e : A) : ℤ :=
  if e = a then 2 else mask (fun b => tail b ∉ S) X.undiscountedLower e

omit [Fintype V] [DecidableEq A] in
theorem blue_div (X : K3FractionalFlow tail head I) (w : V) :
    div tail head (blue X) w = realEndpointBalance I.source (I.terminal 0) I.d1 w +
      realEndpointBalance I.source (I.terminal 1) I.d2 w := by
  change _ = realEndpointBalance _ _ (I.demand 0) _ + realEndpointBalance _ _ (I.demand 1) _
  rw [← X.divergence, ← X.divergence]
  simp only [div, blue, Finset.sum_add_distrib]
  ring

omit [Fintype V] [DecidableEq A] in
theorem blue_eq {e : A} (hz : X.commodity 2 e = 0) : blue X e = X.aggregate e := by
  rw [K3FractionalFlow.aggregate, Fin.sum_univ_three, hz, add_zero]
  rfl

theorem anchor_mass (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) : I.d1 + I.d3 < blue X a := by
  have h := LowerThreeAnchor.lower_three_aggregate_gt_total_sub_rho2 X
    (X.pathDecomposition tail head) hm hq a ha
  have h3 := (X.pathDecomposition tail head 2).flow_le_value tail head a
  change X.commodity 2 a ≤ I.d3 at h3
  rw [K3FractionalFlow.aggregate, Fin.sum_univ_three, I.d2_eq_c_add_rho2,
    I.c_eq_d3_of_m_eq_one hm] at h
  unfold blue
  linarith

theorem positive_mass (hm : I.m = 1) (hq : I.q = 1) {e : A}
    (hz : X.commodity 2 e = 0) (hl : 1 ≤ X.undiscountedLower e) : I.d2 ≤ blue X e := by
  rw [blue_eq hz]
  by_contra! hx
  have hb := LowLowerSlack.graph_below_d2_strict_blue X hq e hx
  have h0 : X.normalized 2 e = 0 := by simp [K3FractionalFlow.normalized, hz]
  have hl0 := (LowLowerSlack.graph_lower_zero_iff_normalized_total_le_one X hm hq e).mpr
    (by rw [h0, add_zero]; exact hb.le)
  omega

theorem double_mass (hm : I.m = 1) (hq : I.q = 1) {e : A}
    (hz : X.commodity 2 e = 0) (hl : X.undiscountedLower e = 2) :
    I.d1 + I.d3 < blue X e := by
  have hdec := X.pathDecomposition tail head
  have hs := (X.windows.lower_support e (by omega)).1
  rw [hl, X.rounded_add_lower_eq_max_of_q_one hq] at hs
  norm_num at hs
  have h := (lt_div_iff₀ (show 0 < I.c from I.e2_pos)).mp hs
  have hr : X.roundedAggregate e ≤ 2 * I.c := by
    have h0 := X.normalized_le_one hdec 0 e
    have h1 := X.normalized_le_one hdec 1 e
    rw [X.roundedAggregate_eq_rounded, hz, hq]
    unfold FoundationWindow.rounded
    push_cast
    nlinarith [show 0 < I.c from I.e2_pos]
  have hx := (lt_max_iff.mp h).resolve_left (not_lt.mpr hr)
  rw [blue_eq hz, I.d1_eq_c_add_rho1_of_q_eq_one hq, ← I.c_eq_d3_of_m_eq_one hm]
  linarith

theorem lower_rows (hm : I.m = 1) (hq : I.q = 1)
    (hs : Split tail head X.undiscountedLower a S)
    (hz : ∀ e, tail e ∉ S → X.commodity 2 e = 0) :
    (∀ e, 0 ≤ lower X a S e ∧ lower X a S e ≤ 2) ∧
    (∀ e, 1 ≤ lower X a S e → I.d2 ≤ blue X e) ∧
    (∀ e, lower X a S e = 2 → I.d1 + I.d3 < blue X e) := by
  have hh := anchor_mass hm hq hs.three
  refine ⟨?_, ?_, ?_⟩
  · intro e
    unfold lower
    split
    · decide
    · exact (suffix_rows hm hq hs).bounds e
  · intro e hl
    by_cases he : e = a
    · subst e
      linarith [I.d2_le_d1, I.d3_pos]
    by_cases ht : tail e ∈ S
    · simp [lower, he, mask, ht] at hl
    exact positive_mass hm hq (hz e ht) (by simpa [lower, he, mask, ht] using hl)
  · intro e hl
    by_cases he : e = a
    · exact he.symm ▸ hh
    by_cases ht : tail e ∈ S
    · simp [lower, he, mask, ht] at hl
    exact double_mass hm hq (hz e ht) (by simpa [lower, he, mask, ht] using hl)

/-- The integral blue total is used only to build the suffix. Its own
prefix is discarded even if it misses the original prefix lowers. -/
theorem suffix_of_rounding
    (hs : Split tail head X.undiscountedLower a S) (ht : I.terminal 2 = head a)
    (hz : ∀ e, tail e ∉ S → X.commodity 2 e = 0)
    {N : A → ℤ} (hl : ∀ e, lower X a S e ≤ N e)
    (hu : ∀ e, blue X e < I.d2 → N e ≤ 1)
    (hd : ∀ v, div tail head N v = endpointBalance I.source (I.terminal 0) 1 v +
      endpointBalance I.source (I.terminal 1) 1 v) :
    ∃ y, Suffix tail head (head a) I.terminal X.Thin X.Mid X.undiscountedLower S y ∧
      Integral y := by
  have hn (e : A) : 0 ≤ N e := by
    refine le_trans ?_ (hl e)
    unfold lower mask
    split
    · decide
    · split
      · exact X.undiscountedLower_nonneg e
      · exact le_rfl
  obtain ⟨p, q, hpq⟩ := two_paths tail head I.dag (I.terminal_ne_source 0)
    (I.terminal_ne_source 1) hn hd
  have hN : 2 ≤ N a := by simpa [lower] using hl a
  have hp : p.flow a = 1 := by
    have := p.flow_le_one a
    have := q.flow_le_one a
    have := hpq a
    omega
  have hq : q.flow a = 1 := by
    have := q.flow_le_one a
    have := hpq a
    omega
  let f := fun e => (p.flow e : ℝ)
  let g := fun e => (q.flow e : ℝ)
  have hf : RealSTFlow tail head I.source (I.terminal 0) 1 f :=
    ⟨fun e => by dsimp [f]; exact_mod_cast p.flow_nonneg e, p.real_div_flow⟩
  have hg : RealSTFlow tail head I.source (I.terminal 1) 1 g :=
    ⟨fun e => by dsimp [g]; exact_mod_cast q.flow_nonneg e, q.real_div_flow⟩
  let y : Fin 3 → A → ℝ :=
    ![mask (fun e => tail e ∉ S) f, mask (fun e => tail e ∉ S) g, 0]
  have hzero (i : Fin 3) (e : A) (he : tail e ∈ S) : y i e = 0 := by
    fin_cases i <;> simp [y, mask, he]
  have heq (e : A) (he : tail e ∉ S) : y 0 e + y 1 e = (N e : ℝ) := by
    simp [y, mask, he, f, g, ← hpq e]
  have hred (e : A) : y 2 e = 0 := rfl
  have hc (e : A) (he : X.aggregate e < I.d2) : y 0 e + y 1 e ≤ 1 := by
    by_cases h : tail e ∈ S
    · simp [hzero _ e h]
    rw [heq e h]
    exact_mod_cast hu e (by rw [blue_eq (hz e h)]; exact he)
  refine ⟨y, ⟨⟨?_, ?_, ?_, fun e he => hc e he.2⟩, hzero⟩, ?_⟩
  · intro i
    fin_cases i
    · exact (unitSplit hs.down hs.left hs.right hf (by simp [f, hp])).2
    · exact (unitSplit hs.down hs.left hs.right hg (by simp [g, hq])).2
    · change RealSTFlow tail head (head a) (I.terminal 2) 1 0
      simp [RealSTFlow, ht, div, realEndpointBalance]
  · intro e
    by_cases he : tail e ∈ S
    · simp [mask, he, hzero _ e he]
    have hne : e ≠ a := fun h => he (h.symm ▸ hs.left)
    rw [hred, add_zero, heq e he]
    exact_mod_cast (show mask (fun b => tail b ∉ S) X.undiscountedLower e ≤ N e
      by simpa only [lower, if_neg hne] using hl e)
  · intro e he
    rw [hred, add_zero]
    exact hc e (lt_of_lt_of_le he I.d3_le_d2)
  · intro i e
    by_cases he : tail e ∈ S
    · exact ⟨0, by simp [hzero _ e he]⟩
    fin_cases i
    · exact ⟨p.flow e, by simp [y, f, mask, he]⟩
    · exact ⟨q.flow e, by simp [y, g, mask, he]⟩
    · exact ⟨0, by simp [y]⟩


theorem red_q2 (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) (ht : I.terminal 2 = head a) :
    Live.Q2At X := by
  obtain ⟨S, hs, hz⟩ := terminal_split hm hq ha ht
  obtain ⟨hl, ho, hd⟩ := lower_rows hm hq hs hz
  have hD : I.d1 < 2 * I.d3 := by
    rw [I.d1_eq_c_add_rho1_of_q_eq_one hq, ← I.c_eq_d3_of_m_eq_one hm]
    linarith [I.rho1_lt_c]
  have hn (e : A) : 0 ≤ blue X e := add_nonneg (X.nonneg 0 e) (X.nonneg 1 e)
  obtain ⟨N, hN, hc, hv⟩ := BlueRows.round I.dag I.d3_pos I.d3_le_d2 I.d2_le_d1 hD
    hn (blue_div X) hl ho hd
  exact (q2_iff hm hq hs).mpr (suffix_of_rounding hs ht hz hN hc hv)

theorem terminal_q2 (hm : I.m = 1) (hq : I.q = 1)
    (ha : X.undiscountedLower a = 3) (ht : ∃ i, I.terminal i = head a) :
    Live.Q2At X := by
  obtain ⟨i, hi⟩ := ht
  fin_cases i
  · exact blue_q2 hm hq ha (.inl hi)
  · exact blue_q2 hm hq ha (.inr hi)
  · exact red_q2 hm hq ha hi

theorem terminal_common (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (ha : X.undiscountedLower a = 3) (ht : ∃ i, I.terminal i = head a) :
    Live.Common X := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨_, hs, _⟩ := terminal_split hm hq ha hi
  exact AnchorPrefix.terminal_common hm hq ho hs ⟨i, hi⟩
    (terminal_q2 hm hq ha ⟨i, hi⟩)

theorem terminal_js (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (ha : X.undiscountedLower a = 3) (ht : ∃ i, I.terminal i = head a) :
    JS.At X :=
  Live.js_of_common X hm hq (terminal_common hm hq ho ha ht)


namespace Control

open Selectors

abbrev Vertex := Fin 4
abbrev Arc := Fin 4

/-- The second label sends k out of eight units via 0→1→2→3.
Its remaining mass goes directly from 0 to 3. -/
def sample (k m n : ℤ) : Sample Vertex Arc where
  tail := ![0,0,1,2]
  head := ![1,3,2,3]
  s := 0
  t := ![2,3,1]
  d := ![9,8,5]
  D := 8
  u := ![![8,0,8,0], ![k,8-k,k,k], ![8,0,0,0]]
  rules := ⟨[1],[3],[0,2],![m,0,n,0]⟩
  arcs := [0,1,2,3]
  tab := ![[[]],[[0]],[[0,2]],[[1],[0,2,3]]]

theorem sound : (sample 7 3 2).Sound := by
  constructor
  · exact ⟨Fin.val, by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem boundary : (sample 5 2 1).Sound := by
  constructor
  · exact ⟨Fin.val, by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem test :
    sound.K.OpenRegime ∧ sound.K.m = 1 ∧ sound.K.q = 1 ∧
    sound.K.terminal 2 = (sample 7 3 2).head 0 ∧
    sound.X.undiscountedLower 0 = 3 ∧ sound.X.undiscountedLower 2 = 2 ∧
    sound.X.roundedAggregate 0 = 115/8 ∧ sound.X.roundedAggregate 2 = 75/8 ∧
    blue sound.X 0 = 16 ∧ blue sound.X 2 = 16 := by
  refine ⟨sound.openRegime, sound.m_one, sound.q_one, rfl, ?_⟩
  rw [sound.lower_eq, sound.rounded_eq, sound.rounded_eq]
  norm_num [sample, Sample.normalized, blue, Sample.Sound.X, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

theorem equality :
    boundary.X.undiscountedLower 0 = 2 ∧ boundary.X.undiscountedLower 2 = 1 ∧
    blue boundary.X 0 = 14 ∧ blue boundary.X 2 = 14 := by
  rw [boundary.lower_eq]
  norm_num [sample, blue, Sample.Sound.X, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem applied : Live.Q2At sound.X ∧ Live.Common sound.X ∧ JS.At sound.X := by
  have h : sound.X.undiscountedLower 0 = 3 := test.2.2.2.2.1
  have ht : ∃ i, sound.K.terminal i = (sample 7 3 2).head 0 := ⟨2, rfl⟩
  exact ⟨terminal_q2 sound.m_one sound.q_one h ht,
    terminal_common sound.m_one sound.q_one sound.openRegime h ht,
    terminal_js sound.m_one sound.q_one sound.openRegime h ht⟩

end Control

end Msverify.K3.Q2.RedAnchor
