/-
Separate a lower-three anchor using an unlabelled CAP-M1 carrier.
The prefix includes the anchor. Only the suffix still needs a joint
choice, with its original classes and inherited lower rows.
-/
import Msverify.K3.Q2.LastAnchor
import Msverify.K3.Q2.Endpoint
import Msverify.K3.Core.NearSupply
import Msverify.K3.Live.JointCarrier

namespace Msverify.K3.Q2.AnchorPrefix

open JointFractional LastAnchor

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {s : V} {t : Fin 3 → V} {S : Finset V} {d : A}
  {T M : A → Prop} {L : A → ℤ}

/-- A cut just before the last required three-way crossing. -/
structure Split (tail head : A → V) (L : A → ℤ) (d : A) (S : Finset V) : Prop where
  down : ∀ e, head e ∈ S → tail e ∈ S
  left : tail d ∈ S
  right : head d ∉ S
  three : L d = 3
  last : ∀ e, L e = 3 → tail e ∈ S

omit [DecidableEq V] [DecidableEq A] in
theorem split_exists (hdag : IsRankedDAG tail head) (h : ∃ d, L d = 3) :
    ∃ d S, Split tail head L d S := by
  obtain ⟨rank, hr⟩ := hdag
  let D := Finset.univ.filter (fun e => L e = 3)
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image D (fun e => rank (tail e)) (by
    obtain ⟨e, he⟩ := h
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  let S := Finset.univ.filter (fun w => rank w ≤ rank (tail d))
  refine ⟨d, S, ?_, by simp [S], by simp [S, hr d], (Finset.mem_filter.mp hd).2, ?_⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr e).le.trans (Finset.mem_filter.mp he).2⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax e (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he⟩)⟩

/-- The suffix is represented on the original graph by zero extension.
No source or terminal exclusion is imposed on the suffix units. -/
def Suffix (tail head : A → V) (v : V) (t : Fin 3 → V) (T M : A → Prop)
    (L : A → ℤ) (S : Finset V) (y : Fin 3 → A → ℝ) : Prop :=
  Feasible tail head v t T M (mask (fun e => tail e ∉ S) L) y ∧
  ∀ i e, tail e ∈ S → y i e = 0

/-- A real triple with integer coordinates. -/
def Integral (y : Fin 3 → A → ℝ) : Prop :=
  ∀ i e, ∃ n : ℤ, y i e = (n : ℝ)

theorem Split.restrict (hs : Split tail head L d S)
    (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    {y : Fin 3 → A → ℝ} (h : Feasible tail head s t T M L y) :
    Suffix tail head (head d) t T M L S
      (fun i => mask (fun e => tail e ∉ S) (y i)) := by
  have hy := saturated hdag hne h hs.three
  refine ⟨⟨fun i => (unitSplit hs.down hs.left hs.right (h.unit i) (hy i)).2,
    ?_, ?_, ?_⟩, fun i e he => by simp [mask, he]⟩
  · intro e
    by_cases he : tail e ∈ S
    · simp [mask, he]
    · simpa [mask, he] using h.lower e
  · intro e he
    by_cases ht : tail e ∈ S
    · simp [mask, ht]
    · simpa [mask, ht] using h.thin e he
  · intro e he
    by_cases ht : tail e ∈ S
    · simp [mask, ht]
    · simpa [mask, ht] using h.mid e he

/-- Convert every unlabelled carrier into a labelled integral prefix
with exactly the prescribed total on all arcs whose tails lie in S. -/
theorem Split.prefixPaths (hs : Split tail head L d S)
    {N : A → ℤ} (h : Endpoint.Carrier tail head s t M N)
    (hl : ∀ e, L e ≤ N e) (ht : ∀ e, T e → N e ≤ 1) :
    ∃ p : Routing tail head s (fun _ => head d),
      PathFeasible tail head s (fun _ => head d) T M (mask (fun e => tail e ∈ S) L) p ∧
      pathLoad p = mask (fun e => tail e ∈ S) N := by
  have h3 : N d = 3 := le_antisymm (h.load_le_three d) (hs.three ▸ hl d)
  obtain ⟨p, hp⟩ := three_paths h.dag h.terminals h.nonneg h.balance
  let y := fun i e => ((p i).flow e : ℝ)
  have hu (i : Fin 3) : RealSTFlow tail head s (t i) 1 (y i) :=
    ⟨fun a => by dsimp [y]; exact_mod_cast (p i).flow_nonneg a, (p i).real_div_flow⟩
  have hy (i : Fin 3) : y i d = 1 := by
    have he := ((p i).flow_eq_one_iff_mem d).mpr (Endpoint.anchor_used_by_all hp h3 i)
    simp [y, he]
  have hne : head d ≠ s :=
    fun he => hs.right (he.symm ▸ (isolate hs.down hs.left hs.right (hu 0) (hy 0)).1)
  let g := fun i => mask (fun e => tail e ∈ S) (p i).flow
  have hg (i : Fin 3) (w : V) :
      div tail head (g i) w = endpointBalance s (head d) 1 w := by
    let r := mask (fun e => tail e ∉ S) (y i)
    have hr := (unitSplit hs.down hs.left hs.right (hu i) (hy i)).2
    have he : y i = fun e => (g i e : ℝ) + r e := by
      funext e
      by_cases hx : tail e ∈ S <;> simp [g, y, mask, r, hx]
    have hb : div tail head (y i) w =
        (div (M := ℤ) tail head (g i) w : ℝ) + realEndpointBalance (head d) (t i) 1 w := by
      rw [← div_intCast, ← hr.2 w]
      change _ = _ + div tail head r w
      rw [he]
      simp only [div, Finset.sum_add_distrib]
      ring
    rw [(hu i).2 w, ← endpointBalance_one_cast, ← endpointBalance_one_cast] at hb
    have hb' : endpointBalance s (t i) 1 w =
        div tail head (g i) w + endpointBalance (head d) (t i) 1 w := by exact_mod_cast hb
    rw [← endpointBalance_trans s (head d) (t i)] at hb'
    omega
  let F := mask (fun e => tail e ∈ S) N
  have hF : Endpoint.Carrier tail head s (fun _ => head d) M F := by
    refine ⟨h.dag, fun _ => hne, ?_, ?_, ?_⟩
    · intro e
      unfold F mask
      split
      · exact h.nonneg e
      · exact le_rfl
    · intro e he
      unfold F mask
      split
      · exact h.mid e he
      · decide
    · intro w
      have hsum : F = fun e => g 0 e + g 1 e + g 2 e := by
        funext e
        by_cases he : tail e ∈ S <;> simp [F, g, mask, he, ← hp, pathLoad]
      rw [hsum, div_pointwise_add, div_pointwise_add, hg, hg, hg]
      rfl
  obtain ⟨R, hR, hm⟩ := hF.labelable_iff_no_bad.mpr (by
    rintro ⟨_, _, hbad⟩
    exact hbad.first hbad.third)
  obtain ⟨q, hq, hload⟩ := extend_third h.dag hF.terminals hF.balance R hR
  refine ⟨q, ⟨?_, ?_, ?_⟩, hload⟩
  · intro e
    change _ ≤ pathLoad q e
    rw [hload]
    unfold F mask
    split
    · exact hl e
    · exact le_rfl
  · intro e he
    change pathLoad q e ≤ 1
    rw [hload]
    unfold F mask
    split
    · exact ht e he
    · decide
  · intro e he
    have hmid := hm e he
    rw [← hload, pathLoad, hq] at hmid
    exact le_of_add_le_add_right hmid

omit [Fintype V] in
theorem paste {p : Routing tail head s (fun _ => head d)} {N : A → ℤ}
    (hp : PathFeasible tail head s (fun _ => head d) T M
       (mask (fun e => tail e ∈ S) L) p)
    (hload : pathLoad p = mask (fun e => tail e ∈ S) N)
    {y : Fin 3 → A → ℝ} (hy : Suffix tail head (head d) t T M L S y) :
    Feasible tail head s t T M L (fun i e => ((p i).flow e : ℝ) + y i e) := by
  have hz (e : A) (he : tail e ∉ S) (i : Fin 3) : (p i).flow e = 0 := by
    have hb := congrFun hload e
    simp [pathLoad, mask, he] at hb
    have := (p 0).flow_nonneg e
    have := (p 1).flow_nonneg e
    have := (p 2).flow_nonneg e
    fin_cases i <;> simp <;> omega
  have hf := hp.toFeasible
  refine ⟨fun i => ⟨fun e => add_nonneg ((hf.unit i).1 e) ((hy.1.unit i).1 e), ?_⟩,
    ?_, ?_, ?_⟩
  · intro w
    have h1 := (hf.unit i).2 w
    have h2 := (hy.1.unit i).2 w
    simp only [div, Finset.sum_add_distrib, realEndpointBalance] at h1 h2 ⊢
    linarith
  · intro e
    by_cases he : tail e ∈ S
    · simpa [mask, he, hy.2 _ e he] using hf.lower e
    · simpa [mask, he, hz e he] using hy.1.lower e
  · intro e ha
    by_cases he : tail e ∈ S
    · simpa [hy.2 _ e he] using hf.thin e ha
    · simpa [hz e he] using hy.1.thin e ha
  · intro e ha
    by_cases he : tail e ∈ S
    · simpa [hy.2 _ e he] using hf.mid e ha
    · simpa [hz e he] using hy.1.mid e ha

theorem integral_paths (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    {y : Fin 3 → A → ℝ} (hy : Feasible tail head s t T M L y) (hi : Integral y) :
    ∃ p, PathFeasible tail head s t T M L p ∧ ∀ i e, y i e = ((p i).flow e : ℝ) := by
  choose f hf using hi
  have hn (i : Fin 3) (a : A) : 0 ≤ f i a := by
    have hh := (hy.unit i).1 a
    rw [hf] at hh
    exact_mod_cast hh
  have hd (i : Fin 3) (v : V) : div tail head (f i) v = endpointBalance s (t i) 1 v := by
    have h := (hy.unit i).2 v
    rw [show y i = fun e => (f i e : ℝ) from funext (hf i),
      div_intCast, ← endpointBalance_one_cast] at h
    exact_mod_cast h
  choose p hp using fun i =>
    exists_directedPath_eq_integerUnitFlow tail head (hne i) hdag (f i) (hn i) (hd i)
  refine ⟨p, ⟨?_, ?_, ?_⟩, fun i e => by rw [hf, hp]⟩
  · intro e
    have h := hy.lower e
    simp only [hf, hp] at h
    exact_mod_cast h
  · intro e he
    have h := hy.thin e he
    simp only [hf, hp] at h
    exact_mod_cast h
  · intro e he
    have h := hy.mid e he
    simp only [hf, hp] at h
    exact_mod_cast h

variable {X : K3FractionalFlow tail head I}

theorem suffix_rows (hm : I.m = 1) (hq : I.q = 1)
    (hs : Split tail head X.undiscountedLower d S) :
    Rows X.Thin X.Mid (mask (fun e => tail e ∉ S) X.undiscountedLower) 2 := by
  obtain ⟨C, _⟩ := Caps.absorbed X hm
  have hd := X.pathDecomposition tail head
  refine ⟨fun _ ht he => (not_lt.mpr he.1) ht, ?_, ?_, ?_⟩
  · intro e
    by_cases he : tail e ∈ S
    · simp [mask, he]
    have h3 := mt (hs.last e) he
    have hb := (C.lower e).trans ((Endpoint.of_capped X C hq).load_le_three e)
    have := X.undiscountedLower_nonneg e
    simp only [mask, if_pos he]
    omega
  · intro e he
    simp [mask, (k3_window_certificate X hd).thin_lower_zero e he]
  · intro e he
    have := X.undiscountedLower_le_one_of_mid hd e he
    unfold mask
    split <;> omega

/-- A literal lower-three anchor can be separated before repairing any
fractional rows. Prefix and suffix choices need not come from one carrier. -/
theorem real_iff (hm : I.m = 1) (hq : I.q = 1)
    (hs : Split tail head X.undiscountedLower d S) :
    (∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y) ↔
    ∃ y, Suffix tail head (head d) I.terminal X.Thin X.Mid X.undiscountedLower S y := by
  refine ⟨fun ⟨_, h⟩ => ⟨_, hs.restrict I.dag I.terminal_ne_source h⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨C, _⟩ := Caps.absorbed X hm
  obtain ⟨p, hp, he⟩ := hs.prefixPaths (Endpoint.of_capped X C hq) C.lower C.thin_cap
  exact ⟨_, paste hp he hy⟩

theorem q2_iff (hm : I.m = 1) (hq : I.q = 1)
    (hs : Split tail head X.undiscountedLower d S) :
    Live.Q2At X ↔
    ∃ y, Suffix tail head (head d) I.terminal X.Thin X.Mid X.undiscountedLower S y ∧
      Integral y := by
  rw [Live.q2_iff_triple X hq]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨_, hs.restrict I.dag I.terminal_ne_source hp.toFeasible, ?_⟩
    intro i e
    by_cases he : tail e ∈ S
    · exact ⟨0, by simp [mask, he]⟩
    · exact ⟨(p i).flow e, by simp [mask, he]⟩
  · rintro ⟨y, hy, hi⟩
    obtain ⟨C, _⟩ := Caps.absorbed X hm
    obtain ⟨p, hp, he⟩ := hs.prefixPaths (Endpoint.of_capped X C hq) C.lower C.thin_cap
    suffices hi2 : Integral (fun i e => ((p i).flow e : ℝ) + y i e) by
      obtain ⟨q, hq0, _⟩ := integral_paths I.dag I.terminal_ne_source (paste hp he hy) hi2
      exact ⟨q, hq0⟩
    intro i e
    obtain ⟨n, hn⟩ := hi i e
    exact ⟨(p i).flow e + n, by simp [hn]⟩

/-- Every capped total labels when some anchor ends at a blue terminal.
This works before choosing a last anchor and allows coincident terminals. -/
theorem blue_label (C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2)
    (hq : I.q = 1) (hd : X.undiscountedLower d = 3)
    (hb : I.terminal 0 = head d ∨ I.terminal 1 = head d) :
    ∃ P, Foundation.CarrierPathFeasible X P C.carrier := by
  have hc := Endpoint.of_capped X C hq
  rw [Endpoint.carrierPath_iff_labelable X C, hc.labelable_iff_no_bad]
  rintro ⟨_, _, h⟩
  have hclosed := Endpoint.closed_of_in_zero hc.nonneg h.entering
  have hr := hc.anchor_reaches (Endpoint.lower_three_forces_anchor X C hq hd)
  have hh := hclosed.back hr h.third
  rcases hb with hb | hb
  · exact h.first (hb.symm ▸ hh)
  · exact h.second (hb.symm ▸ hh)

theorem blue_q2 (hm : I.m = 1) (hq : I.q = 1) (hd : X.undiscountedLower d = 3)
    (hb : I.terminal 0 = head d ∨ I.terminal 1 = head d) : Live.Q2At X := by
  obtain ⟨C, _⟩ := Caps.absorbed X hm
  obtain ⟨P, hp⟩ := blue_label C hq hd hb
  exact ⟨P, C.carrier, hp⟩

/-- If only red ends at the cut head, the suffix consists of two blue
units. Their destinations need not be distinct from each other. -/
theorem round_blue_suffix {v : V} {y : Fin 3 → A → ℝ}
    (hdag : IsRankedDAG tail head) (h0 : t 0 ≠ v) (h1 : t 1 ≠ v) (h2 : t 2 = v)
    (hf : Suffix tail head v t T M L S y) :
    ∃ z, Suffix tail head v t T M L S z ∧ Integral z := by
  have hr := hf.1.unit 2
  have hz : ∀ e, y 2 e = 0 := RealDecomposition.zero_of_zero_div tail head hdag hr.1
    (fun w => by rw [hr.2, h2]; simp [realEndpointBalance])
  obtain ⟨p, q, h⟩ := BlueCompletion.roundPair tail head hdag h0 h1
    (hf.1.unit 0) (hf.1.unit 1)
  let z : Fin 3 → A → ℝ := ![fun e => (p.flow e : ℝ), fun e => (q.flow e : ℝ), 0]
  refine ⟨z, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨fun e => by change (0 : ℝ) ≤ p.flow e; exact_mod_cast p.flow_nonneg e,
        p.real_div_flow⟩
    · exact ⟨fun e => by change (0 : ℝ) ≤ q.flow e; exact_mod_cast q.flow_nonneg e,
        q.real_div_flow⟩
    · change RealSTFlow tail head v (t 2) 1 0
      simp [RealSTFlow, h2, div, realEndpointBalance]
  · intro e
    have hl := h.lower e (mask (fun a => tail a ∉ S) L e)
      (by simpa [hz] using hf.1.lower e)
    simp [z]
    exact_mod_cast hl
  · intro e he
    have hu := h.upper e 1 (by simpa [hz] using hf.1.thin e he)
    simp [z]
    exact_mod_cast hu
  · intro e he
    have hu := h.upper e 1 (by simpa using hf.1.mid e he)
    simp [z]
    exact_mod_cast hu
  · intro i e he
    have hu := h.upper e 0 (by simp [hf.2 _ e he])
    have hp := p.flow_nonneg e
    have hq := q.flow_nonneg e
    have hp0 : p.flow e = 0 := by omega
    have hq0 : q.flow e = 0 := by omega
    fin_cases i <;> simp [z, hp0, hq0]
  · intro i e
    fin_cases i
    · exact ⟨p.flow e, rfl⟩
    · exact ⟨q.flow e, rfl⟩
    · exact ⟨0, by simp [z]⟩

/-- When at least one destination is reached, the remaining difficulty
is precisely real feasibility of the inherited suffix. -/
theorem terminal_iff (hm : I.m = 1) (hq : I.q = 1)
    (hs : Split tail head X.undiscountedLower d S) (ht : ∃ i, I.terminal i = head d) :
    Live.Q2At X ↔
    ∃ y, Suffix tail head (head d) I.terminal X.Thin X.Mid X.undiscountedLower S y := by
  constructor
  · intro h
    obtain ⟨y, hy, _⟩ := (q2_iff hm hq hs).mp h
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    by_cases hb : I.terminal 0 = head d ∨ I.terminal 1 = head d
    · exact blue_q2 hm hq hs.three hb
    push Not at hb
    have h2 : I.terminal 2 = head d := by
      obtain ⟨i, hi⟩ := ht
      fin_cases i
      · exact (hb.1 hi).elim
      · exact (hb.2 hi).elim
      · exact hi
    exact (q2_iff hm hq hs).mpr (round_blue_suffix I.dag hb.1 hb.2 h2 hy)

/-- Keep the additional band cap only where the suffix is still to be chosen. -/
def SuffixCap (X : K3FractionalFlow tail head I) (S : Finset V) (y : Fin 3 → A → ℝ) : Prop :=
  ∀ e, tail e ∉ S → X.aggregate e < I.d2 + I.d3 → y 0 e + y 1 e + y 2 e ≤ 2

/-- The prefix can be chosen from Q1 rather than from the Q2 witness.
This preserves the extra cap on the entire prefix. -/
theorem common_iff (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hs : Split tail head X.undiscountedLower d S) :
    Live.Common X ↔
    ∃ y, Suffix tail head (head d) I.terminal X.Thin X.Mid X.undiscountedLower S y ∧
      Integral y ∧ SuffixCap X S y := by
  rw [Live.common_iff X hm]
  constructor
  · rintro ⟨P, N, hN, ht⟩
    obtain ⟨p, _, hp, hf⟩ := (carrierPath_iff_triple X hq N P).mp hN
    refine ⟨_, hs.restrict I.dag I.terminal_ne_source hf.toFeasible, ?_, ?_⟩
    · intro i e
      by_cases he : tail e ∈ S
      · exact ⟨0, by simp [mask, he]⟩
      · exact ⟨(p i).flow e, by simp [mask, he]⟩
    · intro e he hx
      have hh := ht e hx
      rw [← hp, pathLoad] at hh
      simp only [mask, if_pos he]
      exact_mod_cast hh
  · rintro ⟨y, hy, hi, hcap⟩
    obtain ⟨W⟩ := (Q1.lemmaOM_of_flow X hm hq ho).1
    obtain ⟨ht, hc⟩ := (Live.s2x_bounds_iff X hm W.carrier).mp (fun a => (W.bounds a).2)
    let C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2 :=
      ⟨W.carrier,fun a => (X.undiscountedLower_nonneg a).trans (W.bounds a).1,
        fun a => (W.bounds a).1, ht, fun a ha => hc a (by linarith [ha.2,I.d3_pos]),W.divergence⟩
    obtain ⟨p, hp, hload⟩ := hs.prefixPaths (Endpoint.of_capped X C hq) C.lower C.thin_cap
    have hi' : Integral (fun i e => ((p i).flow e : ℝ) + y i e) := by
      intro i e
      obtain ⟨n, hn⟩ := hi i e
      exact ⟨(p i).flow e + n, by simp [hn]⟩
    obtain ⟨q, hf, heq⟩ := integral_paths I.dag I.terminal_ne_source (paste hp hload hy) hi'
    refine ⟨q 2, pathLoad q, (carrierPath_iff_triple X hq _ _).mpr ⟨q, rfl, rfl, hf⟩, ?_⟩
    intro e hx
    have he : (pathLoad q e : ℝ) = (pathLoad p e : ℝ) + (y 0 e + y 1 e + y 2 e) := by
      simp only [pathLoad, Int.cast_add, ← heq]
      ring
    rw [hload] at he
    by_cases hS : tail e ∈ S
    · simp only [mask, if_pos hS, hy.2 _ e hS, add_zero] at he
      have hz : pathLoad q e = C.carrier e := by exact_mod_cast he
      rw [hz]
      exact hc e hx
    · simp only [mask, if_neg hS, Int.cast_zero, zero_add] at he
      exact_mod_cast he.trans_le (hcap e hS hx)

theorem terminal_cap (ht : ∃ i, I.terminal i = head d)
    {y : Fin 3 → A → ℝ}
    (h : Suffix tail head (head d) I.terminal X.Thin X.Mid X.undiscountedLower S y) :
    SuffixCap X S y := by
  have hz (i : Fin 3) (hi : I.terminal i = head d) : ∀ e, y i e = 0 :=
    RealDecomposition.zero_of_zero_div tail head I.dag (h.1.unit i).1
      (fun w => by rw [(h.1.unit i).2, hi]; simp [realEndpointBalance])
  intro e _ _
  have hb (i : Fin 3) : y i e ≤ 1 := by
    by_cases hi : I.terminal i = head d
    · rw [hz i hi e]
      exact zero_le_one
    exact ((h.1.unit i).pathDecomposition tail head I.dag hi zero_le_one).flow_le_value
      tail head e
  obtain ⟨i, hi⟩ := ht
  have hh := hz i hi e
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hh <;>
    linarith [hb 0, hb 1, hb 2]

theorem terminal_common (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hs : Split tail head X.undiscountedLower d S) (ht : ∃ i, I.terminal i = head d)
    (h : Live.Q2At X) : Live.Common X := by
  obtain ⟨y, hy, hi⟩ := (q2_iff hm hq hs).mp h
  exact (common_iff hm hq ho hs).mpr ⟨y, hy, hi, terminal_cap ht hy⟩

theorem terminal_js (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hs : Split tail head X.undiscountedLower d S) (ht : ∃ i, I.terminal i = head d)
    (h : ∃ y, Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower y) :
    JS.At X := by
  apply Live.js_of_common X hm hq
  exact terminal_common hm hq ho hs ht ((terminal_iff hm hq hs ht).mpr
    ((real_iff hm hq hs).mp h))

theorem blue_js (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hs : Split tail head X.undiscountedLower d S)
    (hb : I.terminal 0 = head d ∨ I.terminal 1 = head d) : JS.At X := by
  have ht : ∃ i, I.terminal i = head d := hb.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  exact Live.js_of_common X hm hq
    (terminal_common hm hq ho hs ht (blue_q2 hm hq hs.three hb))

end Msverify.K3.Q2.AnchorPrefix
