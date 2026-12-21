/- Whole paths through the blue excess set in the union of the blue supports. -/
import Msverify.K3.Q2.Controls.Frozen
import Msverify.K3.Q2.Selectors.Results
import Msverify.K3.Q2.FractionalProjection
import Msverify.K3.Core.CarrierFeasibility
import Msverify.Foundations.K3Decomposition

namespace Msverify.K3.Q2.DeficientPaths
open FractionalProjection

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

noncomputable def blue (a : A) := X.normalized 0 a + X.normalized 1 a
noncomputable def L (a : A) : ℤ := if 1 < blue X a then 1 else 0
noncomputable def U (a : A) : ExtendedUpper := if 0 < blue X a then none else some 0

omit [Fintype V] in
theorem nn (a : A) : 0 ≤ blue X a :=
  add_nonneg (X.normalized_nonneg _ _) (X.normalized_nonneg _ _)

theorem cut (S : Finset V) (ho : ∀ a ∈ outCut tail head S, ¬0 < blue X a) (i : Commodity3)
    (hi : i = 0 ∨ i = 1) :
    ∑ a ∈ inCut tail head S, X.normalized i a =
      (if I.terminal i ∈ S then 1 else 0) - if I.source ∈ S then 1 else 0 := by
  have h := crossing_identity tail head (X.normalized i) S
  have hz : ∑ a ∈ outCut tail head S, X.normalized i a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hn := le_of_not_gt (ho a ha)
    unfold blue at hn
    rcases hi with rfl|rfl <;> linarith [X.normalized_nonneg 0 a,X.normalized_nonneg 1 a]
  simp_rw [X.div_normalized] at h
  rw [hz,sum_realEndpointBalance] at h
  linarith

omit [Fintype V] in
/-- The total lower count is strictly below total blue inflow if nonzero. -/
theorem strict (E : Finset A) (h : ∑ a ∈ E, L X a ≠ 0) :
    ((∑ a ∈ E, L X a : ℤ) : ℝ) < ∑ a ∈ E, blue X a := by
  push_cast
  refine Finset.sum_lt_sum ?_ ?_
  · intro a _
    unfold L
    split <;> push_cast
    · exact le_of_lt ‹_›
    · exact nn X a
  · obtain ⟨a,ha,hp⟩ : ∃ a ∈ E, 1 < blue X a := by
      by_contra! h'
      exact h (Finset.sum_eq_zero fun a ha => if_neg (not_lt.mpr (h' a ha)))
    exact ⟨a,ha,by simp [L,hp]⟩

theorem test (i : Commodity3) (hi : i = 0 ∨ i = 1) :
    ExtendedHoffmanCutCondition tail head (L X) (U X) (endpointBalance I.source (I.terminal i) 1) := by
  intro S
  by_cases ho : ∃ a ∈ outCut tail head S, 0 < blue X a
  · obtain ⟨a,ha,hp⟩ := ho
    exact Or.inl ⟨a,ha,if_pos hp⟩
  right
  push Not at ho
  have hh (a) (ha : a ∈ outCut tail head S) := not_lt.mpr (ho a ha)
  have hz : ∑ a ∈ outCut tail head S, (U X a).getD 0 = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [U,if_neg (hh a ha)]; rfl
  rw [hz,sum_endpointBalance]
  have h : 0 ≤ ∑ a ∈ inCut tail head S, X.normalized i a :=
    Finset.sum_nonneg fun a _ => X.normalized_nonneg i a
  rw [cut X S hh i hi] at h
  by_cases he : ∑ a ∈ inCut tail head S, L X a = 0
  · rw [he]
    split_ifs at h ⊢ <;> norm_num at *
  have hl := strict X _ he
  unfold blue at hl
  rw [Finset.sum_add_distrib,cut X S hh 0 (Or.inl rfl),cut X S hh 1 (Or.inr rfl)] at hl
  have hh' : (∑ a ∈ inCut tail head S, L X a) <
      ((if I.terminal 0 ∈ S then 1 else 0) - (if I.source ∈ S then 1 else 0)) +
      ((if I.terminal 1 ∈ S then 1 else 0) - (if I.source ∈ S then 1 else 0)) := by
    exact_mod_cast hl
  rcases hi with rfl|rfl <;> split_ifs at hh' ⊢ <;> omega

theorem through (i : Commodity3) (hi : i = 0 ∨ i = 1) :
    ∃ P : DirectedPath tail head I.source (I.terminal i),
      (∀ a, 1 < blue X a → P.flow a = 1) ∧ (∀ a ∈ P.arcs, 0 < blue X a) := by
  have hv : ExtendedBoundsValid (L X) (U X) := by
    intro a
    unfold U L
    split_ifs <;> simp
    linarith
  have hs : ∑ v, endpointBalance I.source (I.terminal i) 1 v = 0 := by
    rw [sum_endpointBalance]; simp
  obtain ⟨f,hf,hd⟩ := extendedBoundedTransshipment_of_cut tail head hv hs (test X i hi)
  obtain ⟨P,hP⟩ := exists_directedPath_eq_integerUnitFlow tail head (I.terminal_ne_source i)
    I.dag f (fun a => (hv a).1.trans (hf a).1) hd
  refine ⟨P,fun a ha => ?_,fun a ha => ?_⟩
  · have h := (hf a).1
    rw [L,if_pos ha,hP] at h
    exact (P.flow_le_one a).antisymm h
  · by_contra hz
    have h := (hf a).2 0 (if_neg hz)
    rw [hP,(P.flow_eq_one_iff_mem _).mpr ha] at h
    omega

theorem deficient (hq : I.q = 1) (hr : I.rho2 ≤ I.rho1)
    (i : Commodity3) (hi : i = 0 ∨ i = 1) :
    ∃ P : DirectedPath tail head I.source (I.terminal i),
      (∀ a, X.roundedAggregate a < I.c * (X.undiscountedLower a : ℝ) → P.flow a = 1) ∧
      (∀ a ∈ P.arcs, 0 < blue X a) := by
  obtain ⟨P,h,hp⟩ := through X i hi
  exact ⟨P,fun a ha => h a (K3FractionalFlow.lower_deficit_blue_support
    X (X.pathDecomposition _ _) hq hr a ha).1,hp⟩

end Msverify.K3.Q2.DeficientPaths

namespace Msverify.K3.Q2.DeficientPaths.Half
open Controls.Frozen Selectors Crossing

def G : Sample Vertex Arc := { sample with
  D := 2
  u := ![![1,1,1,1,0,0,0,0], ![1,1,0,0,1,1,0,0], ![1,1,0,0,0,0,1,1]]
  rules := ⟨[2,3,4,5,6,7],[],[0,1],![1,1,0,0,0,0,0,0]⟩ }

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem checked : G.Sound := by
  constructor
  · exact ⟨Fin.val, by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem loads (a : Arc) (h : a = 0 ∨ a = 1) :
    blue checked.X a = 1 ∧ checked.X.aggregate a = 11 ∧ checked.X.roundedAggregate a = 15/2 ∧
      checked.X.lowerWindow a = 0 ∧ checked.X.undiscountedLower a = 1 := by
  have hr : checked.K.rho1 = 4 := by
    rw [K3Instance.rho1,K3Instance.e1,checked.q_one,checked.e2_eq]
    change ((9 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 4
    norm_num
  have hn : ∀ a, a = 0 ∨ a = 1 → G.original a = 22 ∧ G.normalized a = 3 ∧
      G.u 0 a = 1 ∧ G.u 1 a = 1 ∧ G.rules.lower a = 1 := by decide +kernel
  obtain ⟨hh,hu,h₀,h₁,hl⟩ := hn a h
  have he := checked.X.rounded_add_lower_eq_max_of_q_one checked.q_one a
  rw [hr,checked.aggregate_eq,checked.rounded_eq,hh,hu,show G.D = 2 by decide,
    show G.d 2 = 5 by decide] at he
  rw [blue,checked.normalized_eq,checked.normalized_eq,checked.aggregate_eq,
    checked.rounded_eq,checked.lower_eq,h₀,h₁,hh,hu,hl,show G.D = 2 by decide,
    show G.d 2 = 5 by decide]
  norm_num [max_def] at he ⊢
  linarith

theorem incomparable : ¬ ArcPrecedes G.tail G.head 0 1 ∧ ¬ ArcPrecedes G.tail G.head 1 0 := by
  have hr : ∀ a, (G.tail a).val < (G.head a).val := by decide +kernel
  constructor <;> intro h <;> have := rank_le_of_canReach Fin.val hr h
  · exact (by decide : ¬(G.head 0).val ≤ (G.tail 1).val) this
  · exact (by decide : ¬(G.head 1).val ≤ (G.tail 0).val) this

theorem feasible : Selectors.Witness G ([0,2],[1,5],[0,6]) :=
  checked.witness _ (by decide +kernel) (by decide +kernel)

end Msverify.K3.Q2.DeficientPaths.Half
