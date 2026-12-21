/-
Literal full ordered words on either profile. Construction and slot
checks on arbitrary finite-cap cuts, without assuming a cut violation.
-/
import Msverify.K3.Q1.FullWord
import Msverify.K3.Q1.LemmaOM

namespace Msverify.K3.Q1.Word
open K3Instance K3FractionalFlow
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)

def upper : Option A → A → ExtendedUpper
  | none => s2xUpper X
  | some a => pc1Upper X a

def normalizedFlow : Shape.Flows A := fun i a => X.commodity i a / I.c

/-- No violation premise. The PC1 hypotheses apply only when
there is a designated exit. -/
structure Cut (S : Finset V) (cap : Option A) where
  hm : I.m = 1
  hq : I.q = 1
  ho : I.OpenRegime
  pos : A → ℕ
  topological : IsTopologicalArcPosition tail head pos
  order : OrderedCut (tail := tail) (head := head) pos S
  pre : ∀ i τ, OrderedPrefixCrossingAt tail head I.source (I.demand i)
    (X.commodity i) pos S τ
  finite : ∀ a ∈ outCut tail head S, upper X cap a ≠ none
  star : ∀ a, cap = some a →
    I.source ∉ S ∧ a ∈ outCut tail head S ∧ X.Mid a ∧ X.commodity 2 a = 0

theorem cut_exists (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    {S : Finset V} {cap : Option A}
    (hf : ∀ a ∈ outCut tail head S, upper X cap a ≠ none)
    (hd : ∀ a, cap = some a →
      I.source ∉ S ∧ a ∈ outCut tail head S ∧ X.Mid a ∧ X.commodity 2 a = 0) :
    Nonempty (Cut X S cap) := by
  obtain ⟨pos,inj,top,pre⟩ := X.prefix_crossing tail head (X.pathDecomposition tail head)
  exact ⟨⟨hm,hq,ho,pos,top,OrderedCut.canonical pos inj S,fun i => pre i S,hf,hd⟩⟩

def j (a : A) := I.rho2 * X.normalized 1 a - I.rho1 * (1 - X.normalized 0 a)

def label (a : A) : EntryKind := by
  classical
  exact if 0 < j X a then
    if X.q1Target a = 1 then .a1 else if X.q1Target a = 2 then .a2 else .a3
  else if X.q1Target a = 1 then .b1 else .b2

def classOf (cap : Option A) (a : A) : ExitKind := by
  classical
  exact if cap = some a then .star else if X.Thin a then .thin else .mid

def slot (S : Finset V) (cap : Option A) (a : A) : Slot A :=
  if a ∈ inCut tail head S then
    if X.undiscountedLower a = 0 then .inl a else .inr (.entry (a,label X a))
  else .inr (.exit (a,classOf X cap a))

omit [Fintype V] in
theorem slot_key (S : Finset V) (cap : Option A) (a : A) :
    key (slot X S cap a) = a := by
  unfold slot
  split_ifs <;> rfl

omit [Fintype V] in
theorem slot_signed (S : Finset V) (cap : Option A) (a : A) (f : A → ℝ) :
    signed f (slot X S cap a) =
      OrderedCut.signedMass (tail := tail) (head := head) f S a := by
  unfold slot OrderedCut.signedMass
  split_ifs <;> rfl

variable {X} {S : Finset V} {cap : Option A}

namespace Cut

variable (d : Cut X S cap)

def shape : Shape A where
  p := I.q1Parameters d.hm d.hq d.ho
  pc := cap.isSome
  src := decide (I.source ∈ S)
  term := fun i => decide (I.terminal i ∈ S)
  word := d.order.arcs.map (slot X S cap)

theorem keys : d.shape.word.map key = d.order.arcs := by
  simp [shape,List.map_map,Function.comp_def,slot_key]

theorem distinct_keys : (d.shape.word.map key).Nodup := by
  rw [d.keys]
  exact d.order.nodup

theorem scaleD (i : Commodity3) : d.shape.demand i = I.demand i / I.c := by
  have hp : 0 < I.c := I.e2_pos
  fin_cases i
  · change 1 + I.rho1 / I.c = I.d1 / I.c
    rw [I.d1_eq_c_add_rho1_of_q_eq_one d.hq, add_div,div_self hp.ne']
  · change 1 + I.rho2 / I.c = I.d2 / I.c
    rw [I.d2_eq_c_add_rho2, add_div,div_self hp.ne']
  · change 1 = I.d3 / I.c
    rw [← I.c_eq_d3_of_m_eq_one d.hm, div_self hp.ne']

theorem scaled (i : Commodity3) (a : A) :
    normalizedFlow X i a / d.shape.demand i = X.normalized i a := by
  rw [d.scaleD]
  exact div_div_div_cancel_right₀ I.e2_pos.ne' _ _

theorem box (a : A) (i : Commodity3) :
    0 ≤ normalizedFlow X i a ∧ normalizedFlow X i a ≤ d.shape.demand i := by
  rw [d.scaleD]
  exact ⟨div_nonneg (X.nonneg i a) I.e2_pos.le, div_le_div_of_nonneg_right
    (PathDecomposition.flow_le_value tail head (X.pathDecomposition tail head i) a)
    I.e2_pos.le⟩

theorem scaled_expr (a : A) :
    Shape.expr d.shape.p (normalizedFlow X 0 a) (normalizedFlow X 1 a) = j X a / I.c := by
  unfold Shape.expr
  have h0 : 1 + d.shape.p.alpha = d.shape.demand 0 := rfl
  have h1 : 1 + d.shape.p.beta = d.shape.demand 1 := rfl
  rw [h0,h1,d.scaled,d.scaled]
  change I.rho2 / I.c * _ - I.rho1 / I.c * _ = _
  unfold j
  ring

theorem scaled_rounded (a : A) :
    Shape.rounded d.shape.p (normalizedFlow X 0 a) (normalizedFlow X 1 a)
      (normalizedFlow X 2 a) = X.roundedAggregate a / I.c := by
  unfold Shape.rounded
  have h0 : 1 + d.shape.p.alpha = d.shape.demand 0 := rfl
  have h1 : 1 + d.shape.p.beta = d.shape.demand 1 := rfl
  rw [h0,h1,d.scaled,d.scaled]
  have hr : X.roundedAggregate a =
      I.c * X.normalized 0 a + I.c * X.normalized 1 a + X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [d.hq]
    norm_num
  rw [hr]
  unfold normalizedFlow
  have hc : 0 < I.c := I.e2_pos
  field_simp

include d in
theorem label_spec (a : A) (hn : X.undiscountedLower a ≠ 0) :
    ((label X a).target : ℤ) = X.undiscountedLower a ∧
      ((label X a).isAnchor = true ↔ 0 < j X a) := by
  classical
  have hp := lt_of_le_of_ne (X.undiscountedLower_nonneg a) hn.symm
  have hlo := X.q1Target_pos a hp
  have hc := X.q1Target_cast a hp
  by_cases h : 0 < j X a
  · have hhi := X.q1Target_le_three (X.pathDecomposition tail head) d.hm d.hq a hp
    simp only [label, if_pos h]
    split_ifs <;> simp [EntryKind.target, EntryKind.isAnchor, h] <;> omega
  · have hhi := X.q1_branchB_target_le_two (X.pathDecomposition tail head)
      d.hm d.hq a hp (le_of_not_gt h)
    simp only [label, if_neg h]
    split_ifs <;> simp [EntryKind.target, EntryKind.isAnchor, h] <;> omega

theorem branch (a : A) (hn : X.undiscountedLower a ≠ 0) :
    d.shape.branch (normalizedFlow X) a (label X a) := by
  obtain ⟨ht,ha⟩ := d.label_spec a hn
  have ht' : ((label X a).target : ℝ) = X.undiscountedLower a := by exact_mod_cast ht
  have hs := ((k3_window_certificate X (X.pathDecomposition tail head)).lower_support a hn).1
  change (X.undiscountedLower a : ℝ) < (X.roundedAggregate a + max (j X a) 0) / I.c at hs
  unfold Shape.branch
  rw [ht']
  split
  · rename_i h
    have hpos := ha.mp h
    rw [max_eq_left hpos.le,add_div] at hs
    have hi := Shape.corrected d.shape.p (normalizedFlow X 0 a)
      (normalizedFlow X 1 a) (normalizedFlow X 2 a)
    rw [d.scaled_expr,d.scaled_rounded] at hi
    rw [d.scaled_expr]
    exact ⟨div_nonneg hpos.le I.e2_pos.le, by linarith⟩
  · rename_i h
    rw [max_eq_right (le_of_not_gt (mt ha.mpr h)),add_zero] at hs
    rw [d.scaled_rounded]
    exact hs

omit [Fintype V] [DecidableEq A] in
theorem scaled_total (a : A) :
    normalizedFlow X 0 a + normalizedFlow X 1 a + normalizedFlow X 2 a =
      X.aggregate a / I.c := by
  simp [normalizedFlow,K3FractionalFlow.aggregate,Fin.sum_univ_three]
  ring

include d in
theorem exit_spec {a : A} (ha : a ∈ outCut tail head S) :
    upper X cap a = some (classOf X cap a).units ∧
    X.aggregate a / I.c < (classOf X cap a).cost d.shape.p d.shape.pc ∧
    ((classOf X cap a) = .star ↔ cap = some a) := by
  classical
  have hf := d.finite a ha
  have hp : 0 < I.c := I.e2_pos
  have h1 : X.aggregate a < I.d3 → X.aggregate a / I.c < 1 := by
    rw [← I.c_eq_d3_of_m_eq_one d.hm]
    exact (div_lt_one hp).mpr
  have h2 : X.aggregate a < I.d2 → X.aggregate a / I.c < 1 + d.shape.p.beta := by
    change _ → X.aggregate a / I.c < 1 + I.rho2 / I.c
    rw [I.d2_eq_c_add_rho2,← div_lt_div_iff_of_pos_right hp,add_div,div_self hp.ne']
    exact id
  cases cap with
  | none =>
    by_cases ht : X.Thin a
    · simpa [upper,s2xUpper,classOf,ht,ExitKind.cost,ExitKind.units] using h1 ht
    · have hw : X.aggregate a < 2 * I.c + I.rho2 := by
        by_contra hbad
        exact hf (by simp [upper,s2xUpper,ht,hbad])
      have he : X.aggregate a / I.c < 2 + I.rho2 / I.c := by
        have hlt := (div_lt_div_iff_of_pos_right hp).mpr hw
        rwa [add_div,mul_div_cancel_right₀ _ hp.ne'] at hlt
      simpa [upper,s2xUpper,classOf,ht,hw,ExitKind.cost,ExitKind.units,shape] using he
  | some b =>
    by_cases he : a = b
    · subst b
      have hmid := (d.star a rfl).2.2.1
      simpa [upper,pc1Upper,classOf,ExitKind.cost,ExitKind.units] using h2 hmid.2
    by_cases ht : X.Thin a
    · simpa [upper,pc1Upper,simultaneousCapUpper,classOf,he,Ne.symm he,
        ht,ExitKind.cost,ExitKind.units] using h1 ht
    · have hm : X.Mid a := by
        by_contra hbad
        exact hf (by simp [upper,pc1Upper,simultaneousCapUpper,he,ht,hbad])
      simpa [upper,pc1Upper,simultaneousCapUpper,classOf,he,Ne.symm he,ht,
        ExitKind.cost,ExitKind.units,hm,d.hq,shape] using h2 hm.2

end Cut
end
end Msverify.K3.Q1.Word
