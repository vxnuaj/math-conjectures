/-
Real totals and the projected blue cut system for Q2. See RealProjection.md.
-/
import Msverify.Foundations.RealTransshipment
import Msverify.K3.Q2.Endpoint
import Msverify.K3.Q2.Crossing.Obstructions

namespace Msverify.K3.Q2.RealProjection

open JointFractional BlueCompletion

universe v a
variable {V : Type v} {A : Type a}

/-- A grouped blue flow with two unit balances and the mid cap. -/
structure Blue [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (M : A → Prop) (g : A → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ g e
  balance : ∀ w, div tail head g w = (Endpoint.blue s t w : ℝ)
  mid : ∀ e, M e → g e ≤ 1

/-- The Minkowski sum in (6.1) written as an existential equality. -/
def Splits [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (M : A → Prop) (h : A → ℝ) : Prop :=
  ∃ g r, Blue tail head s t M g ∧ RealSTFlow tail head s (t 2) 1 r ∧
    ∀ e, g e + r e = h e

/-- The intersection on both sides of (6.2). The total h stays fixed. -/
structure Eligible [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (T M : A → Prop) (L : A → ℤ) (h : A → ℝ) : Prop where
  split : Splits tail head s t M h
  lower : ∀ e, (L e : ℝ) ≤ h e
  thin : ∀ e, T e → h e ≤ 1

/-- Total balance, including multiplicities if destinations coincide. -/
def Balanced [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (h : A → ℝ) : Prop :=
  ∀ w, div tail head h w = (allBalance s t w : ℝ)

/-- The retained base hypotheses of (6.4a). -/
structure Base [Fintype A] [DecidableEq V] (tail head : A → V)
    (s : V) (t : Fin 3 → V) (M : A → Prop) (h : A → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ h e
  balance : Balanced tail head s t h
  mid : ∀ e, M e → h e ≤ 2

noncomputable def cap (M : A → Prop) (h : A → ℝ) (e : A) : ℝ := by
  classical
  exact if M e then min (h e) 1 else h e

variable [Fintype A] [DecidableEq V]

/-- Capacitated blue cut system (6.3). -/
def Cuts (tail head : A → V) (s : V) (t : Fin 3 → V) (M : A → Prop) (h : A → ℝ) : Prop :=
  ∀ S : Finset V, (∑ w ∈ S, (Endpoint.blue s t w : ℝ)) ≤ ∑ e ∈ outCut tail head S, cap M h e

/-- The full family (6.4) includes the empty selection on every cut. -/
def LinearRows [DecidableEq A] (tail head : A → V) (s : V) (t : Fin 3 → V)
    (M : A → Prop) (h : A → ℝ) : Prop :=
  ∀ S : Finset V, ∀ D ⊆ Endpoint.mids M (outCut tail head S),
    (∑ w ∈ S, (Endpoint.blue s t w : ℝ)) ≤ (∑ e ∈ outCut tail head S \ D, h e) + (D.card : ℝ)

/-- The special singleton rows (6.5) omit the mid load cap. -/
def SpecialRows [DecidableEq A] (tail head : A → V) (s : V) (t : Fin 3 → V)
    (M : A → Prop) (h : A → ℝ) : Prop :=
  ∀ S : Finset V, s ∈ S → t 0 ∉ S → t 1 ∉ S → t 2 ∈ S →
    ∀ e ∈ Endpoint.mids M (outCut tail head S), 1 ≤ ∑ f ∈ (outCut tail head S).erase e, h f

variable {tail head : A → V} {s : V} {t : Fin 3 → V} {T M : A → Prop} {L : A → ℤ}
variable {h g r : A → ℝ} {y : Fin 3 → A → ℝ}

omit [Fintype A] in
theorem balance_eq (s : V) (t : Fin 3 → V) (w : V) :
    (allBalance s t w : ℝ) = (Endpoint.blue s t w : ℝ) + realEndpointBalance s (t 2) 1 w := by
  rw [allBalance, Int.cast_add, endpointBalance_one_cast]
  rfl

theorem Splits.nonneg (H : Splits tail head s t M h) (e : A) : 0 ≤ h e := by
  obtain ⟨_, _, hg, hr, heq⟩ := H
  rw [← heq]
  exact add_nonneg (hg.nonneg e) (hr.1 e)

theorem Splits.balanced (H : Splits tail head s t M h) : Balanced tail head s t h := by
  obtain ⟨g, r, hg, hr, heq⟩ := H
  intro w
  rw [balance_eq, ← hg.balance w, ← hr.2 w, ← funext heq]
  unfold div
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Choosing g in this box leaves exactly the red unit by subtraction. -/
theorem splits_iff_box (hb : Balanced tail head s t h) :
    Splits tail head s t M h ↔
    ∃ g : A → ℝ, (∀ e, 0 ≤ g e ∧ g e ≤ cap M h e) ∧
      ∀ w, div tail head g w = (Endpoint.blue s t w : ℝ) := by
  constructor
  · rintro ⟨g, r, hg, hr, heq⟩
    refine ⟨g, fun e => ⟨hg.nonneg e, ?_⟩, hg.balance⟩
    have hle : g e ≤ h e := (le_add_of_nonneg_right (hr.1 e)).trans_eq (heq e)
    unfold cap
    split_ifs with hm
    · exact le_min hle (hg.mid e hm)
    · exact hle
  · rintro ⟨g, hg, hd⟩
    refine ⟨g, fun e => h e - g e, ⟨fun e => (hg e).1, hd, ?_⟩, ⟨?_, ?_⟩,
      fun e => add_sub_cancel _ _⟩
    · intro e he
      apply (hg e).2.trans
      simp [cap, he]
    · intro e
      apply sub_nonneg.mpr ((hg e).2.trans _)
      unfold cap
      split_ifs <;> simp
    · intro w
      have heq : div tail head (fun e => h e - g e) w =
          div tail head h w - div tail head g w := by
        unfold div
        simp_rw [Finset.sum_sub_distrib]
        ring
      rw [heq, hb, hd, balance_eq, add_sub_cancel_left]

variable [Fintype V]

/-- Real blue feasibility, without assuming the mid cap of two. -/
theorem splits_iff_cuts :
    Splits tail head s t M h ↔
    (∀ e, 0 ≤ h e) ∧ Balanced tail head s t h ∧ Cuts tail head s t M h := by
  have cut (hb : Balanced tail head s t h) :
      Splits tail head s t M h ↔ (∀ e, 0 ≤ cap M h e) ∧
        (∑ w, (Endpoint.blue s t w : ℝ)) = 0 ∧ Cuts tail head s t M h := by
    rw [splits_iff_box hb, RealTransshipment.iff_cut]
    simp [RealTransshipment.bound, Cuts]
  constructor
  · intro H
    exact ⟨H.nonneg, H.balanced, ((cut H.balanced).mp H).2.2⟩
  · rintro ⟨hn, hb, hc⟩
    refine (cut hb).mpr ⟨?_, ?_, hc⟩
    · intro e
      unfold cap
      split_ifs <;> simp [hn]
    · rw [← Int.cast_sum]
      simp [Endpoint.blue, Finset.sum_add_distrib, sum_endpointBalance]

variable [DecidableEq A]

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Each choice of D upper-bounds the capacity sum. Selecting the
mid exits with load at least one attains equality, including ties. -/
theorem cap_linear (E : Finset A) (z : ℝ) :
    z ≤ (∑ e ∈ E, cap M h e) ↔
    ∀ D ⊆ Endpoint.mids M E, z ≤ (∑ e ∈ E \ D, h e) + (D.card : ℝ) := by
  classical
  have hsub : Endpoint.mids M E ⊆ E := fun _ he => (Endpoint.mem_mids.mp he).1
  constructor
  · intro hz D hD
    rw [← Finset.sum_sdiff (hD.trans hsub) (f := cap M h)] at hz
    apply hz.trans
    apply add_le_add
    · apply Finset.sum_le_sum
      intro e _
      unfold cap
      split_ifs <;> simp
    · suffices (∑ e ∈ D, cap M h e) ≤ ∑ _e ∈ D, (1 : ℝ) by simpa using this
      apply Finset.sum_le_sum
      intro e he
      simp [cap, (Endpoint.mem_mids.mp (hD he)).2]
  · intro hall
    let D := (Endpoint.mids M E).filter (fun e => 1 ≤ h e)
    have hD : D ⊆ Endpoint.mids M E := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff (hD.trans hsub) (f := cap M h)]
    have heq : (∑ e ∈ E \ D, cap M h e) = ∑ e ∈ E \ D, h e := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp he
      unfold cap
      split_ifs with hm
      · apply min_eq_left
        exact le_of_not_ge fun h1 =>
          heD (Finset.mem_filter.mpr ⟨Endpoint.mem_mids.mpr ⟨heE, hm⟩, h1⟩)
      · rfl
    have ht : (∑ e ∈ D, cap M h e) = ∑ _e ∈ D, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hi, h1⟩ := Finset.mem_filter.mp he
      simp [cap, (Endpoint.mem_mids.mp hi).2, h1]
    rw [heq, ht]
    simpa using hall D hD

omit [Fintype V] in
theorem cuts_iff_linear : Cuts tail head s t M h ↔ LinearRows tail head s t M h :=
  forall_congr' fun S => cap_linear (outCut tail head S) _

theorem splits_iff_linear :
    Splits tail head s t M h ↔
    (∀ e, 0 ≤ h e) ∧ Balanced tail head s t h ∧ LinearRows tail head s t M h := by
  rw [splits_iff_cuts, cuts_iff_linear]

omit [Fintype V] [DecidableEq A] in
theorem Balanced.cut (hb : Balanced tail head s t h) (S : Finset V) :
    (∑ e ∈ outCut tail head S, h e) - (∑ e ∈ inCut tail head S, h e) =
      ProjectionCuts.totalBalance (decide (s ∈ S)) (decide (t 0 ∈ S))
        (decide (t 1 ∈ S)) (decide (t 2 ∈ S)) := by
  rw [← crossing_identity]
  unfold Balanced at hb
  simp_rw [hb]
  rw [← Int.cast_sum]
  by_cases hs : s ∈ S <;> simp [allBalance, Finset.sum_add_distrib,
    sum_endpointBalance, ProjectionCuts.totalBalance, hs] <;> ring

omit [Fintype V] [DecidableEq A] [Fintype A] in
theorem sum_blue (s : V) (t : Fin 3 → V) (S : Finset V) :
    (∑ w ∈ S, (Endpoint.blue s t w : ℝ)) =
      ProjectionCuts.blueBalance (decide (s ∈ S)) (decide (t 0 ∈ S))
        (decide (t 1 ∈ S)) := by
  rw [← Int.cast_sum]
  by_cases hs : s ∈ S <;> simp [Endpoint.blue, Finset.sum_add_distrib,
    sum_endpointBalance, ProjectionCuts.blueBalance, hs] <;> ring

omit [Fintype V] in
theorem Base.linear_iff_special (H : Base tail head s t M h) :
    LinearRows tail head s t M h ↔ SpecialRows tail head s t M h := by
  apply forall_congr'
  intro S
  have hs := ProjectionCuts.linearized_family_iff_special _ _ _ _
    (outCut tail head S) (Endpoint.mids M (outCut tail head S)) h
    (∑ e ∈ inCut tail head S, h e) (fun _ he => (Endpoint.mem_mids.mp he).1)
    (fun e _ => H.nonneg e) (Finset.sum_nonneg fun e _ => H.nonneg e)
    (fun e he => H.mid e (Endpoint.mem_mids.mp he).2) (H.balance.cut S)
  rw [← sum_blue] at hs
  simpa only [decide_eq_true_eq, decide_eq_false_iff_not] using hs

/-- A red unit has load at most one on a DAG. -/
theorem Splits.base (H : Splits tail head s t M h)
    (hdag : IsRankedDAG tail head) (hne : t 2 ≠ s) : Base tail head s t M h := by
  refine ⟨H.nonneg, H.balanced, ?_⟩
  obtain ⟨g, r, hg, hr, heq⟩ := H
  intro e he
  have hle := (hr.pathDecomposition tail head hdag hne zero_le_one).flow_le_value tail head e
  linarith [hg.mid e he, heq e]

/-- The special rows characterize membership when combined with
nonnegativity, all balances, and the retained mid cap. -/
theorem splits_iff_special (hdag : IsRankedDAG tail head) (hne : t 2 ≠ s) :
    Splits tail head s t M h ↔ Base tail head s t M h ∧ SpecialRows tail head s t M h := by
  constructor
  · intro H
    have hbase := H.base hdag hne
    exact ⟨hbase, hbase.linear_iff_special.mp (splits_iff_linear.mp H).2.2⟩
  · rintro ⟨hbase, hspec⟩
    exact splits_iff_linear.mpr
      ⟨hbase.nonneg, hbase.balance, hbase.linear_iff_special.mpr hspec⟩

/-! ## Grouping the blue labels and recovering paths -/

/-- Split a nonnegative blue vector into two flows with the two
required destinations, preserving every arc of the original vector. -/
theorem Blue.units (H : Blue tail head s t M g) (hdag : IsRankedDAG tail head)
    (h0 : t 0 ≠ s) (h1 : t 1 ≠ s) :
    ∃ p q, RealSTFlow tail head s (t 0) 1 p ∧ RealSTFlow tail head s (t 1) 1 q ∧
      ∀ e, p e + q e = g e := by
  let u : Fin 2 → V := ![t 0, t 1]
  have hu (i : Fin 2) : u i ≠ s := by
    fin_cases i
    · exact h0
    · exact h1
  have hf : FractionalMultiflow tail head s u (fun _ => 1) g := by
    refine ⟨H.nonneg, fun w => ?_⟩
    rw [H.balance, Endpoint.blue, Int.cast_add, endpointBalance_one_cast,
      endpointBalance_one_cast, multiflowBalance, Fin.sum_univ_two]
    rfl
  obtain ⟨x, hdec, heq⟩ := hf.exists_pathDecomposition tail head hdag hu (fun _ => zero_le_one)
  refine ⟨x 0, x 1, (hdec 0).realSTFlow tail head, (hdec 1).realSTFlow tail head, ?_⟩
  intro e
  simpa [Fin.sum_univ_two] using heq e

/-- Total and grouped blue flows of a given triple. -/
noncomputable def blueTotal (y : Fin 3 → A → ℝ) (e : A) : ℝ := y 0 e + y 1 e

noncomputable def total (y : Fin 3 → A → ℝ) (e : A) : ℝ := blueTotal y e + y 2 e

omit [Fintype V] [DecidableEq A] in
theorem eligible_of_joint (hy : Feasible tail head s t T M L y) :
    Eligible tail head s t T M L (total y) := by
  refine ⟨⟨blueTotal y, y 2, ⟨?_, ?_, hy.mid⟩, hy.unit 2, fun _ => rfl⟩,
    hy.lower, hy.thin⟩
  · intro e
    exact add_nonneg ((hy.unit 0).1 e) ((hy.unit 1).1 e)
  · intro w
    rw [Endpoint.blue, Int.cast_add, endpointBalance_one_cast, endpointBalance_one_cast,
      ← (hy.unit 0).2 w, ← (hy.unit 1).2 w]
    unfold div blueTotal
    simp_rw [Finset.sum_add_distrib]
    ring

/-- The same total occurs in the projected and the three-label systems. -/
theorem eligible_iff_joint (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s) :
    Eligible tail head s t T M L h ↔
    ∃ y, Feasible tail head s t T M L y ∧ total y = h := by
  constructor
  · intro H
    obtain ⟨g, r, hg, hr, heq⟩ := H.split
    obtain ⟨p, q, hp, hq, hpq⟩ := hg.units hdag (hne 0) (hne 1)
    let y : Fin 3 → A → ℝ := ![p, q, r]
    have ht (e : A) : y 0 e + y 1 e + y 2 e = h e := by
      change p e + q e + r e = h e
      rw [hpq, heq]
    refine ⟨y, ⟨?_, ?_, ?_, ?_⟩, funext ht⟩
    · intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
    · intro e
      rw [ht e]
      exact H.lower e
    · intro e he
      rw [ht e]
      exact H.thin e he
    · intro e he
      exact (hpq e).trans_le (hg.mid e he)
  · rintro ⟨y, hy, rfl⟩
    exact eligible_of_joint hy

/-- The complete graph projection, with all lower and thin rows at the
same prescribed real total h. -/
theorem joint_iff_projected (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s) :
    (∃ y, Feasible tail head s t T M L y ∧ total y = h) ↔
    Base tail head s t M h ∧ SpecialRows tail head s t M h ∧
      (∀ e, (L e : ℝ) ≤ h e) ∧ (∀ e, T e → h e ≤ 1) := by
  rw [← eligible_iff_joint hdag hne]
  constructor
  · intro H
    obtain ⟨hb, hs⟩ := (splits_iff_special hdag (hne 2)).mp H.split
    exact ⟨hb, hs, H.lower, H.thin⟩
  · rintro ⟨hb, hs, hl, ht⟩
    exact ⟨(splits_iff_special hdag (hne 2)).mpr ⟨hb, hs⟩, hl, ht⟩

omit [Fintype V] in
theorem special_cast_iff (N : A → ℤ) :
    SpecialRows tail head s t M (fun e => (N e : ℝ)) ↔
    Endpoint.SpecialRows tail head s t M N := by
  constructor
  · intro H S hs h0 h1 h2 e he
    have h := H S hs h0 h1 h2 e he
    dsimp only at h
    exact_mod_cast h
  · intro H S hs h0 h1 h2 e he
    dsimp only
    exact_mod_cast H S hs h0 h1 h2 e he

/-- At a fixed integer total the real carrier criterion is equivalent
to labelled paths with exactly that total. -/
theorem eligible_integer_iff_paths (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (N : A → ℤ) :
    Eligible tail head s t T M L (fun e => (N e : ℝ)) ↔
    ∃ p, PathFeasible tail head s t T M L p ∧ pathLoad p = N := by
  constructor
  · intro H
    obtain ⟨hbase, hspecial⟩ := (splits_iff_special hdag (hne 2)).mp H.split
    have C : Endpoint.Carrier tail head s t M N := by
      refine ⟨hdag, hne, ?_, ?_, ?_⟩
      · intro e
        exact_mod_cast hbase.nonneg e
      · intro e he
        exact_mod_cast hbase.mid e he
      · intro w
        have hd := hbase.balance w
        rw [div_intCast] at hd
        exact_mod_cast hd
    obtain ⟨R, hR, hm⟩ := C.labelable_iff_special.mpr ((special_cast_iff N).mp hspecial)
    obtain ⟨p, hp, hsum⟩ := extend_third hdag hne C.balance R hR
    refine ⟨p, ⟨?_, ?_, ?_⟩, hsum⟩
    · intro e
      change L e ≤ pathLoad p e
      rw [hsum]
      exact_mod_cast H.lower e
    · intro e he
      change pathLoad p e ≤ 1
      rw [hsum]
      exact_mod_cast H.thin e he
    · intro e he
      have hle := hm e he
      rw [← hsum, pathLoad, hp] at hle
      omega
  · rintro ⟨p, hp, rfl⟩
    apply (eligible_iff_joint hdag hne).mpr
    refine ⟨_, hp.toFeasible, ?_⟩
    funext e
    simp [total, blueTotal, pathLoad]

/-- The universal integer-point assertion (6.2) at a given lower limit.
The selected total may differ from the given real one. -/
def Selection (j : ℤ) : Prop :=
  ∀ {V : Type v} {A : Type a} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin 3 → V) (T M : A → Prop) (L : A → ℤ),
    IsRankedDAG tail head → (∀ i, t i ≠ s) → Function.Injective t →
    LastAnchor.Rows T M L j → (∃ h, Eligible tail head s t T M L h) →
      ∃ N : A → ℤ, Eligible tail head s t T M L (fun e => (N e : ℝ))

theorem selection_iff (j : ℤ) : Selection.{v,a} j ↔ LastAnchor.E.{v,a} j := by
  constructor
  · intro H V A _ _ _ _ tail head s t T M L hdag hne ht hrows y hy
    obtain ⟨N, hN⟩ := H tail head s t T M L hdag hne ht hrows ⟨_, eligible_of_joint hy⟩
    obtain ⟨p, hp, _⟩ := (eligible_integer_iff_paths hdag hne N).mp hN
    exact ⟨p, hp⟩
  · rintro H V A _ _ _ _ tail head s t T M L hdag hne ht hrows ⟨h, hh⟩
    obtain ⟨y, hy, _⟩ := (eligible_iff_joint hdag hne).mp hh
    obtain ⟨p, hp⟩ := H tail head s t T M L hdag hne ht hrows y hy
    exact ⟨_, (eligible_integer_iff_paths hdag hne _).mpr ⟨p, hp, rfl⟩⟩

theorem selection_three_iff_two : Selection.{v,a} 3 ↔ Selection.{v,a} 2 := by
  rw [selection_iff, selection_iff, LastAnchor.three_iff_two]

theorem refutations : ¬ Selection.{0,0} 1 ∧ ¬ Selection.{0,0} 2 ∧ ¬ Selection.{0,0} 3 :=
  ⟨fun h => Crossing.Small.refutes ((selection_iff 1).mp h),
    fun h => Crossing.Origin.refutes ((selection_iff 2).mp h),
    fun h => Crossing.refutes_three ((selection_iff 3).mp h)⟩

/-! ## Special cases where a total can be selected -/

omit [DecidableEq A] in
/-- Round a real network vector, preserving each integer bound on an arc. -/
theorem round_balance {d : V → ℤ} {z : A → ℝ} (hn : ∀ e, 0 ≤ z e)
    (hd : ∀ w, div tail head z w = (d w : ℝ)) :
    ∃ n : A → ℤ, Rounded z n ∧ (∀ e, 0 ≤ n e) ∧ ∀ w, div tail head n w = d w := by
  classical
  have hs : ∑ w, d w = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum, Int.cast_zero]
    simp_rw [← hd]
    exact RealTransshipment.sum_div_zero tail head z
  obtain ⟨n, hbox, hdiv⟩ := exists_integral_floor_ceil_flow tail head hn hd hs
  have hr : Rounded z n :=
    ⟨fun e k hk => (Int.le_floor.mpr hk).trans (hbox e).1,
      fun e k hk => (hbox e).2.trans (Int.ceil_le.mpr hk)⟩
  exact ⟨n, hr, fun e => hr.lower e 0 (by simpa using hn e), hdiv⟩

/-- Without mid rows one may round the total itself. -/
theorem no_mid (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y) (hempty : ∀ e, ¬ M e) :
    ∃ p, PathFeasible tail head s t T M L p ∧ Rounded (total y) (pathLoad p) := by
  have H := eligible_of_joint hy
  obtain ⟨N, hr, hn, hd⟩ := round_balance (d := allBalance s t)
    (tail := tail) (head := head) H.split.nonneg H.split.balanced
  obtain ⟨p, hp⟩ := three_paths hdag hne hn hd
  rw [← hp] at hr
  refine ⟨p, ⟨?_, ?_, ?_⟩, hr⟩
  · intro e
    exact hr.lower e _ (H.lower e)
  · intro e he
    exact hr.upper e 1 (by simpa using H.thin e he)
  · intro e he
    exact (hempty e he).elim

/-- A scalar check on the two grouped loads. The lower row must hold
after rounding both groups down, and the thin row after rounding both up. -/
def Compatible (T : A → Prop) (L : A → ℤ) (y : Fin 3 → A → ℝ) : Prop :=
  ∀ e, L e ≤ ⌊blueTotal y e⌋ + ⌊y 2 e⌋ ∧ (T e → ⌈blueTotal y e⌉ + ⌈y 2 e⌉ ≤ 1)

/-- Independent group rounding under just the compatibility check. -/
theorem independent (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y) (hc : Compatible T L y) :
    ∃ p, PathFeasible tail head s t T M L p ∧
      Rounded (blueTotal y) (fun e => (p 0).flow e + (p 1).flow e) ∧
      Rounded (y 2) (p 2).flow := by
  obtain ⟨P, Q, hblue⟩ := roundPair tail head hdag (hne 0) (hne 1) (hy.unit 0) (hy.unit 1)
  have hred := hy.unit 2
  have hdiv (w : V) : div tail head (y 2) w = (endpointBalance s (t 2) 1 w : ℝ) := by
    rw [endpointBalance_one_cast, hred.2]
  obtain ⟨n, hr, hn, hd⟩ := round_balance hred.1 hdiv
  obtain ⟨R, hR⟩ := exists_directedPath_eq_integerUnitFlow tail head (hne 2) hdag n hn hd
  rw [funext hR] at hr
  refine ⟨triple (t := t) P Q R, ⟨?_, ?_, ?_⟩, hblue, hr⟩
  · intro e
    exact (hc e).1.trans (add_le_add
      (hblue.lower e _ (Int.floor_le _)) (hr.lower e _ (Int.floor_le _)))
  · intro e he
    exact (add_le_add (hblue.upper e _ (Int.le_ceil _))
      (hr.upper e _ (Int.le_ceil _))).trans ((hc e).2 he)
  · intro e he
    exact hblue.upper e 1 (by simpa using hy.mid e he)

omit [Fintype V] [DecidableEq A] in
/-- It suffices to check integrality on arcs with positive lower or
thin upper rows, and the integral group may vary from arc to arc. -/
theorem compatible_of_local (hy : Feasible tail head s t T M L y)
    (hloc : ∀ e, 0 < L e ∨ T e →
      (∃ z : ℤ, blueTotal y e = z) ∨ (∃ z : ℤ, y 2 e = z)) :
    Compatible T L y := by
  intro e
  by_cases h : 0 < L e ∨ T e
  · have hlo : L e ≤ ⌊blueTotal y e + y 2 e⌋ := Int.le_floor.mpr (hy.lower e)
    have hhi (ht : T e) : ⌈blueTotal y e + y 2 e⌉ ≤ 1 :=
      Int.ceil_le.mpr (by simpa [blueTotal] using hy.thin e ht)
    rcases hloc e h with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp only [hk, Int.floor_intCast, Int.ceil_intCast, Int.floor_intCast_add,
        Int.ceil_intCast_add] at hlo hhi ⊢
      exact ⟨hlo, hhi⟩
    · simp only [hk, Int.floor_intCast, Int.ceil_intCast, Int.floor_add_intCast,
        Int.ceil_add_intCast] at hlo hhi ⊢
      exact ⟨hlo, hhi⟩
  · have hn : 0 ≤ blueTotal y e := add_nonneg ((hy.unit 0).1 e) ((hy.unit 1).1 e)
    have hl : L e ≤ 0 := le_of_not_gt fun hpos => h (Or.inl hpos)
    exact ⟨hl.trans (add_nonneg (Int.floor_nonneg.mpr hn)
      (Int.floor_nonneg.mpr ((hy.unit 2).1 e))), fun he => (h (Or.inr he)).elim⟩

/-- With no thin rows and no positive lowers the two groups are uncoupled. -/
theorem uncoupled (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y) (ht : ∀ e, ¬ T e) (hl : ∀ e, L e ≤ 0) :
    ∃ p, PathFeasible tail head s t T M L p := by
  have hc : Compatible T L y := compatible_of_local hy fun e he =>
    (he.elim (hl e).not_gt (ht e)).elim
  obtain ⟨p, hp, _⟩ := independent hdag hne hy hc
  exact ⟨p, hp⟩

/-- One integral group suffices. The output retains every arc of that
group and rounds the other within its own floor and ceiling. -/
theorem one_group (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y)
    (hi : Integral (blueTotal y) ∨ Integral (y 2)) :
    ∃ p, PathFeasible tail head s t T M L p ∧
      Rounded (blueTotal y) (fun e => (p 0).flow e + (p 1).flow e) ∧
      Rounded (y 2) (p 2).flow := by
  apply independent hdag hne hy
  apply compatible_of_local hy
  intro e _
  rcases hi with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨_, hz e⟩
  · exact Or.inr ⟨_, hz e⟩

/-- The unique red path case needs no strictness on the mid rows. -/
theorem unique_red (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y)
    (hu : Subsingleton (DirectedPath tail head s (t 2))) :
    ∃ p, PathFeasible tail head s t T M L p := by
  obtain ⟨p, hp, _⟩ := one_group hdag hne hy
    (Or.inr (integral_of_unique tail head hdag (hne 2) (hy.unit 2) hu))
  exact ⟨p, hp⟩

/-- Every feasible triple with no integral solution has a coupling
row with both groups fractional. -/
theorem joint_fractionality_required (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hy : Feasible tail head s t T M L y)
    (hfail : ¬ ∃ p, PathFeasible tail head s t T M L p) :
    ∃ e, (0 < L e ∨ T e) ∧ (∀ z : ℤ, blueTotal y e ≠ z) ∧ (∀ z : ℤ, y 2 e ≠ z) := by
  by_contra! hno
  have hc : Compatible T L y := by
    apply compatible_of_local hy
    intro e he
    by_cases h : ∃ z : ℤ, blueTotal y e = z
    · exact Or.inl h
    · push Not at h
      exact Or.inr (hno e he h)
  obtain ⟨p, hp, _⟩ := independent hdag hne hy hc
  exact hfail ⟨p, hp⟩

/-! ## Literal Q2 applications -/

variable {I : K3Instance tail head}

/-- At q = 1, the original carrier/path problem for each N has an
equivalent integer-point statement. No abstract selection assumption. -/
theorem literal_iff_eligible (X : K3FractionalFlow tail head I) (hq : I.q = 1)
    (N : A → ℤ) :
    (∃ R, Foundation.CarrierPathFeasible X R N) ↔
      Eligible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower
        (fun e => (N e : ℝ)) := by
  rw [eligible_integer_iff_paths I.dag I.terminal_ne_source]
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨p, _, heq, hp⟩ := (carrierPath_iff_triple X hq N R).mp hR
    exact ⟨p, hp, heq⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨p 2, (carrierPath_iff_triple X hq _ _).mpr ⟨p, rfl, heq, hp⟩⟩

/-- A conditional literal rule using only the grouped rounding rows,
with no further restriction on the literal lower counts. -/
theorem carrierPath_of_compatible (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1)
    (hc : Compatible X.Thin X.undiscountedLower X.normalized) :
    ∃ N R, Foundation.CarrierPathFeasible X R N := by
  have hy : Feasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower
      X.normalized := by
    refine ⟨fun i => ⟨X.normalized_nonneg i, X.div_normalized i⟩, ?_,
      fun e he => (LowLowerSlack.graph_thin_strict_total X hm hq e he).le,
      fun e he => (LowLowerSlack.graph_below_d2_strict_blue X hq e he.2).le⟩
    intro e
    have hlo : (X.undiscountedLower e : ℝ) ≤
        (⌊blueTotal X.normalized e⌋ : ℝ) + (⌊X.normalized 2 e⌋ : ℝ) := by
      exact_mod_cast (hc e).1
    exact hlo.trans (add_le_add (Int.floor_le _) (Int.floor_le _))
  obtain ⟨p, hp, _⟩ := independent I.dag I.terminal_ne_source hy hc
  exact ⟨pathLoad p, p 2, (carrierPath_iff_triple X hq _ _).mpr ⟨p, rfl, rfl, hp⟩⟩

/-- With low lowers, uniqueness of the third path suffices. -/
theorem carrierPath_of_unique_red (X : K3FractionalFlow tail head I)
    (hm : I.m = 1) (hq : I.q = 1) (hlo : ∀ e, X.undiscountedLower e ≤ 1)
    (hu : Subsingleton (DirectedPath tail head I.source (I.terminal 2))) :
    ∃ N R, Foundation.CarrierPathFeasible X R N := by
  obtain ⟨p, hp⟩ := unique_red I.dag I.terminal_ne_source
    (normalized_strict X hm hq hlo).toFeasible hu
  exact ⟨pathLoad p, p 2, (carrierPath_iff_triple X hq _ _).mpr ⟨p, rfl, rfl, hp⟩⟩

/-! ## Sharpness and obstruction controls -/

omit [DecidableEq A] [Fintype V] in
theorem balanced_cast {N : A → ℤ} (hb : ∀ w, div tail head N w = allBalance s t w) :
    Balanced tail head s t (fun e => (N e : ℝ)) := by
  intro w
  rw [div_intCast, hb]

/-- Every special row is vacuous because the only mid arc ends at red.
A cap of two is nevertheless violated and no split exists. -/
theorem missing_mid_cap :
    let tail : Fin 4 → Fin 5 := ![0, 1, 2, 2]
    let head : Fin 4 → Fin 5 := ![1, 2, 3, 4]
    let t : Fin 3 → Fin 5 := ![3, 4, 2]
    let M := fun e : Fin 4 => e = 1
    let N : Fin 4 → ℤ := ![3, 3, 1, 1]
    let h := fun e => (N e : ℝ)
    IsRankedDAG tail head ∧ (∀ i, t i ≠ 0) ∧ Function.Injective t ∧
      (∀ e, 0 ≤ h e) ∧ Balanced tail head 0 t h ∧ SpecialRows tail head 0 t M h ∧
      ¬ Splits tail head 0 t M h := by
  intro tail head t M N h
  have hd : IsRankedDAG tail head := ⟨Fin.val, by decide +kernel⟩
  have hn : ∀ i, t i ≠ 0 := by decide +kernel
  refine ⟨hd, hn, ?_, ?_, balanced_cast (N := N) (by decide +kernel), ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · have hz : ∀ e, 0 ≤ N e := by decide +kernel
    intro e
    unfold h
    exact_mod_cast hz e
  · intro S _ _ _ hr e he
    obtain ⟨hexit, hm⟩ := Endpoint.mem_mids.mp he
    change e = 1 at hm
    subst e
    exact ((Finset.mem_filter.mp hexit).2.2 hr).elim
  · intro H
    have hmid := (H.base hd (hn 2)).mid 1 rfl
    change ((3 : ℤ) : ℝ) ≤ 2 at hmid
    norm_num at hmid

/-- Without the special rows a balanced, mid-capped carrier can have
one doubled mid carrying both blue units through a cut. -/
theorem missing_special :
    let tail : Fin 4 → Fin 5 := ![0, 1, 1, 0]
    let head : Fin 4 → Fin 5 := ![1, 2, 3, 4]
    let t : Fin 3 → Fin 5 := ![2, 3, 4]
    let M := fun e : Fin 4 => e = 0
    let N : Fin 4 → ℤ := ![2, 1, 1, 1]
    let h := fun e => (N e : ℝ)
    IsRankedDAG tail head ∧ (∀ i, t i ≠ 0) ∧ Function.Injective t ∧
      Base tail head 0 t M h ∧ ¬ SpecialRows tail head 0 t M h ∧
      ¬ Splits tail head 0 t M h := by
  intro tail head t M N h
  have hd : IsRankedDAG tail head := ⟨Fin.val, by decide +kernel⟩
  have hn : ∀ i, t i ≠ 0 := by decide +kernel
  have hf : ¬ SpecialRows tail head 0 t M h := by
    intro H
    let S : Finset (Fin 5) := {0, 4}
    have hout : outCut tail head S = {0} := by decide +kernel
    have hmid : 0 ∈ Endpoint.mids M (outCut tail head S) :=
      Endpoint.mem_mids.mpr ⟨by simp [hout], rfl⟩
    have hrow := H S (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) 0 hmid
    norm_num [hout] at hrow
  refine ⟨hd, hn, ?_, ⟨?_, balanced_cast (N := N) (by decide +kernel), ?_⟩, hf,
    fun H => hf ((splits_iff_special hd (hn 2)).mp H).2⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · have hz : ∀ e, 0 ≤ N e := by decide +kernel
    intro e
    unfold h
    exact_mod_cast hz e
  · have hz : ∀ e, N e ≤ 2 := by decide +kernel
    intro e _
    unfold h
    exact_mod_cast hz e

/-- A genuinely nonintegral total with two half-weight red paths. -/
theorem fractional_control :
    let tail : Fin 5 → Fin 5 := ![0, 1, 0, 1, 0]
    let head : Fin 5 → Fin 5 := ![1, 2, 3, 4, 4]
    let t : Fin 3 → Fin 5 := ![2, 3, 4]
    let M := fun e : Fin 5 => e = 0
    let h : Fin 5 → ℝ := ![3/2, 1, 1, 1/2, 1/2]
    IsRankedDAG tail head ∧ (∀ i, t i ≠ 0) ∧ Function.Injective t ∧
      ¬ Integral h ∧ Splits tail head 0 t M h ∧ SpecialRows tail head 0 t M h := by
  intro tail head t M h
  have hd : IsRankedDAG tail head := ⟨Fin.val, by decide +kernel⟩
  have hn : ∀ i, t i ≠ 0 := by decide +kernel
  let G : Fin 5 → ℤ := ![1, 1, 1, 0, 0]
  let R : Fin 5 → ℤ := ![1, 0, 0, 1, 1]
  have hg : Blue tail head 0 t M (fun e => (G e : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · have hz : ∀ e, 0 ≤ G e := by decide +kernel
      intro e
      exact_mod_cast hz e
    · have hb : ∀ w, div tail head G w = Endpoint.blue 0 t w := by decide +kernel
      intro w
      rw [div_intCast, hb]
    · have hz : ∀ e, G e ≤ 1 := by decide +kernel
      intro e _
      exact_mod_cast hz e
  have hr : RealSTFlow tail head 0 (t 2) 1 (fun e => (1/2 : ℝ) * (R e : ℝ)) := by
    constructor
    · have hz : ∀ e, 0 ≤ R e := by decide +kernel
      intro e
      exact mul_nonneg (by norm_num) (by exact_mod_cast hz e)
    · have hb : ∀ w, div tail head R w = 2 * endpointBalance 0 (t 2) 1 w := by decide +kernel
      intro w
      rw [div_const_mul _ _ _ (fun e => (R e : ℝ)), div_intCast, hb,
        Int.cast_mul, endpointBalance_one_cast]
      push_cast
      ring
  have H : Splits tail head 0 t M h := by
    refine ⟨_, _, hg, hr, ?_⟩
    intro e
    fin_cases e <;> norm_num [h, G, R]
  refine ⟨hd, hn, ?_, ?_, H, ((splits_iff_special hd (hn 2)).mp H).2⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · rintro ⟨z, hz⟩
    have heq : (3 : ℝ) / 2 = z 0 := hz 0
    have h2 : (3 : ℤ) = 2 * z 0 := by
      have : (3 : ℝ) = 2 * (z 0 : ℝ) := by linarith
      exact_mod_cast this
    omega

/-- Exit load minus the largest mid exit, taking zero if there are none. -/
noncomputable def combined (tail head : A → V) (M : A → Prop)
    (h : A → ℝ) (S : Finset V) : ℝ := by
  classical
  let E := outCut tail head S
  let W := insert 0 ((Endpoint.mids M E).image h)
  exact (∑ e ∈ E, h e) - W.max' (Finset.insert_nonempty _ _)

omit [Fintype V] [DecidableEq A] in
theorem combined_unit (S : Finset V) (M : A → Prop) :
    combined tail head M (fun _ => 1) S =
      ((outCut tail head S).card : ℝ) -
        if (Endpoint.mids M (outCut tail head S)).Nonempty then 1 else 0 := by
  classical
  unfold combined
  dsimp only
  congr 1
  · simp
  let D := Endpoint.mids M (outCut tail head S)
  by_cases hd : D.Nonempty
  · rw [if_pos hd]
    refine le_antisymm ?_ ?_
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact zero_le_one
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
        exact le_rfl
    · apply Finset.le_max'
      obtain ⟨e, he⟩ := hd
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  · have heq : Endpoint.mids M (outCut tail head S) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hd
    simp [heq]

/-- Exit load net of its largest mid contribution need not be
submodular, even for a total realized by an integral path triple. -/
theorem combined_not_submodular :
    let tail : Fin 5 → Fin 6 := ![0, 1, 0, 2, 0]
    let head : Fin 5 → Fin 6 := ![1, 3, 2, 4, 5]
    let t : Fin 3 → Fin 6 := ![3, 4, 5]
    let M := fun e : Fin 5 => e = 1 ∨ e = 3
    let F := combined tail head M (fun _ => 1)
    let X : Finset (Fin 6) := {0, 1, 5}
    let Y : Finset (Fin 6) := {0, 2, 5}
    IsRankedDAG tail head ∧ (∀ i, t i ≠ 0) ∧ Function.Injective t ∧
      (∃ p, PathFeasible tail head 0 t (fun _ => False) M (fun _ => 0) p ∧
        pathLoad p = fun _ => 1) ∧
      F X = 1 ∧ F Y = 1 ∧ F (X ∩ Y) = 2 ∧ F (X ∪ Y) = 1 ∧
      F X + F Y < F (X ∩ Y) + F (X ∪ Y) := by
  intro tail head t M F X Y
  have hd : IsRankedDAG tail head := ⟨Fin.val, by decide +kernel⟩
  have hn : ∀ i, t i ≠ 0 := by decide +kernel
  let N := fun _ : Fin 5 => (1 : ℤ)
  have hbal : ∀ w, div tail head N w = allBalance 0 t w := by decide +kernel
  have C : Endpoint.Carrier tail head 0 t M N :=
    ⟨hd, hn, fun _ => zero_le_one, fun _ _ => by decide +kernel, hbal⟩
  have hl := C.labelable_of_empty (by
    rintro ⟨e, _, he⟩
    change (1 : ℤ) = 2 at he
    omega)
  have hs := (special_cast_iff N).mpr (C.labelable_iff_special.mp hl)
  have hb : Base tail head 0 t M (fun e => (N e : ℝ)) :=
    ⟨fun e => by simp [N], balanced_cast hbal, fun e _ => by norm_num [N]⟩
  have E : Eligible tail head 0 t (fun _ => False) M (fun _ => 0) (fun e => (N e : ℝ)) :=
    ⟨(splits_iff_special hd (hn 2)).mpr ⟨hb, hs⟩, fun e => by simp [N], fun _ h => h.elim⟩
  have hvalue (S : Finset (Fin 6)) :
      F S = ((outCut tail head S).card : ℝ) -
        if ((outCut tail head S).filter M).Nonempty then 1 else 0 := by
    have heq : Endpoint.mids M (outCut tail head S) = (outCut tail head S).filter M := by
      ext e
      rw [Endpoint.mem_mids, Finset.mem_filter]
    rw [← heq]
    exact combined_unit S M
  have hX : F X = 1 := by
    rw [hvalue, if_pos (by decide +kernel), show (outCut tail head X).card = 2 by decide +kernel]
    norm_num
  have hY : F Y = 1 := by
    rw [hvalue, if_pos (by decide +kernel), show (outCut tail head Y).card = 2 by decide +kernel]
    norm_num
  have hI : F (X ∩ Y) = 2 := by
    rw [hvalue, if_neg (by decide +kernel),
      show (outCut tail head (X ∩ Y)).card = 2 by decide +kernel]
    norm_num
  have hU : F (X ∪ Y) = 1 := by
    rw [hvalue, if_pos (by decide +kernel),
      show (outCut tail head (X ∪ Y)).card = 2 by decide +kernel]
    norm_num
  refine ⟨hd, hn, ?_, (eligible_integer_iff_paths hd hn N).mp E, hX, hY, hI, hU, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · linarith

end Msverify.K3.Q2.RealProjection
