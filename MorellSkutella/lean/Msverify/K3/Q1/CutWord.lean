/-
Simultaneous three-commodity PRE on every prefix, exact conservation
and raw count, including all omitted-from-score zero-target slots.
-/
import Msverify.K3.Q1.CutSlots
import Msverify.K3.Q1.PC1Certificates

namespace Msverify.K3.Q1.Word
open K3Instance K3FractionalFlow OrderedCut
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable {X : K3FractionalFlow tail head I} {S : Finset V} {cap : Option A}

namespace Cut

variable (d : Cut X S cap)

theorem net_slot (X : K3FractionalFlow tail head I) (S : Finset V) (cap : Option A)
    (l : List A) (i : Commodity3) :
    net (l.map (slot X S cap)) (normalizedFlow X i) =
      signedSum (tail := tail) (head := head) (X.commodity i) S l / I.c := by
  have he : normalizedFlow X i = fun a => 1 / I.c * X.commodity i a := by
    funext a
    unfold normalizedFlow
    ring
  rw [he]
  have hs : ∀ f : A → ℝ, net (l.map (slot X S cap)) f =
      signedSum (tail := tail) (head := head) f S l := by
    intro f
    simp only [net, List.map_map, Function.comp_def, slot_signed, signedSum]
  rw [hs, signedSum_smul]
  ring

theorem prefixes (i : Commodity3) {l r : List A}
    (h : d.order.arcs = l ++ r) :
    (if I.source ∈ S then -(I.demand i) else 0) ≤
      signedSum (tail := tail) (head := head) (X.commodity i) S l ∧
    signedSum (tail := tail) (head := head) (X.commodity i) S l ≤
      if I.source ∈ S then 0 else I.demand i := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    simp [signedSum]
    split_ifs <;> simp [le_of_lt (I.demand_pos i)]
  | append_singleton l a ih =>
    have hsplit : d.order.arcs = l ++ a::r := by simpa [List.append_assoc] using h
    have ⟨hl,hu⟩ := ih hsplit
    rcases (d.order.mem_iff a).mp (by simp [hsplit]) with ha | ha
    · refine ⟨hl.trans ?_, d.order.signed_prefix_entry_le (d.pre i) hsplit ha⟩
      simp [signedSum,signedMass,ha,X.nonneg i a]
    · refine ⟨d.order.signed_prefix_exit_lower (d.pre i) hsplit ha, le_trans ?_ hu⟩
      have hn := Finset.disjoint_right.mp (inCut_disjoint_outCut
        (tail := tail) (head := head) S) ha
      simp [signedSum,signedMass,hn,X.nonneg i a]

theorem entry_origin {a k} (ht : .inr (.entry (a,k)) ∈ d.shape.word) :
    X.undiscountedLower a ≠ 0 ∧ k = label X a := by
  obtain ⟨b,_,he⟩ := List.mem_map.mp ht
  have hk := congrArg key he
  rw [slot_key] at hk
  change b = a at hk
  subst b
  unfold slot at he
  split_ifs at he <;> simp_all

theorem exit_origin {a e} (ht : .inr (.exit (a,e)) ∈ d.shape.word) :
    a ∈ outCut tail head S ∧ e = classOf X cap a := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp ht
  have hk := congrArg key he
  rw [slot_key] at hk
  change b = a at hk
  subst b
  have hm := (d.order.mem_iff a).mp hb
  unfold slot at he
  split_ifs at he <;> simp_all

/-- Q1-01 and Q1-20 row maps. All crossings keep their actual
per-commodity masses. This applies even to cuts obeying Hoffman. -/
theorem full : d.shape.Full (normalizedFlow X) := by
  constructor
  · exact fun t _ i => d.box (key t) i
  · intro a k ht
    obtain ⟨hn,rfl⟩ := d.entry_origin ht
    exact d.branch a hn
  · intro a e ht
    obtain ⟨ha,rfl⟩ := d.exit_origin ht
    rw [scaled_total]
    exact (d.exit_spec ha).2.1
  · intro a ht
    obtain ⟨ha,he⟩ := d.exit_origin ht
    have hs := (d.exit_spec ha).2.2.mp he.symm
    simp [normalizedFlow,(d.star a hs).2.2.2]
  · intro l r hs i
    obtain ⟨u,v,h,rfl,rfl⟩ := List.map_eq_append_iff.mp hs
    have ⟨hl,hu⟩ := d.prefixes i h
    have hlo := div_le_div_of_nonneg_right hl I.e2_pos.le
    have hup := div_le_div_of_nonneg_right hu I.e2_pos.le
    rw [net_slot, Shape.debit,d.scaleD]
    by_cases hin : I.source ∈ S <;>
      simp [hin,shape,K3Instance.c,neg_div] at hlo hup ⊢ <;> exact ⟨hlo,hup⟩
  · intro i
    change net (d.order.arcs.map (slot X S cap)) (normalizedFlow X i) = _
    rw [net_slot,d.order.signedSum_of_endpoint_balance (X.divergence i),
      Shape.credit, Shape.debit, d.scaleD, sub_div]
    by_cases hs : I.source ∈ S <;> by_cases ht : I.terminal i ∈ S <;>
      simp [shape,hs,ht]

include d in
theorem star_slot (a : A) :
    stars (slot X S cap a) = if cap = some a then 1 else 0 := by
  classical
  by_cases h : cap = some a
  · have hout := (d.star a h).2.1
    have hn := Finset.disjoint_right.mp (inCut_disjoint_outCut
      (tail := tail) (head := head) S) hout
    simp [slot, hn, h, classOf, stars, atomStars]
  · unfold slot classOf
    split_ifs <;> simp_all [stars,atomStars]

theorem star_count : d.shape.nstar = if cap.isSome then 1 else 0 := by
  change ((d.order.arcs.map (slot X S cap)).map stars).sum = _
  rw [List.map_map, ← List.sum_toFinset _ d.order.nodup]
  simp only [Function.comp_def, d.star_slot]
  cases cap with
  | none => simp
  | some a =>
    have ha : a ∈ d.order.arcs := (d.order.mem_iff a).mpr (.inr (d.star a rfl).2.1)
    simp [ha]

theorem valid : d.shape.valid := by
  rw [Shape.valid, d.star_count]
  change (if cap.isSome then decide (I.source ∈ S) = false ∧ _ else _)
  cases cap with
  | none => simp
  | some a => simp [(d.star a rfl).1]

theorem balance :
    d.shape.balance = (∑ a ∈ inCut tail head S, X.undiscountedLower a) -
      ∑ a ∈ outCut tail head S, (upper X cap a).getD 0 := by
  change ((d.order.arcs.map (slot X S cap)).map raw).sum = _
  rw [List.map_map, ← List.sum_toFinset _ d.order.nodup, d.order.arcs_toFinset]
  have hd := inCut_disjoint_outCut (tail := tail) (head := head) S
  rw [Finset.sum_union hd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    by_cases hz : X.undiscountedLower a = 0
    · simp [slot,ha,hz,raw]
    · simp [slot,ha,hz,raw,atomRaw,(d.label_spec a hz).1]
  · apply Finset.sum_congr rfl
    intro a ha
    have hn := Finset.disjoint_right.mp hd ha
    simp [slot,hn,raw,atomRaw,(d.exit_spec ha).1]

/-- A literal strict cut inequality is precisely the raw word
violation. This equivalence does not lift an arbitrary word to a graph. -/
theorem violation_iff :
    d.shape.violation ↔
      (∑ a ∈ outCut tail head S, (upper X cap a).getD 0) + 1 ≤
        (∑ v ∈ S, absorbedSupply tail head I v) +
        ∑ a ∈ inCut tail head S, X.undiscountedLower a := by
  rw [Shape.violation,d.balance,absorbedSupply_sum,d.hq]
  by_cases hs : I.source ∈ S <;>
    by_cases ht1 : I.terminal 0 ∈ S <;>
    by_cases ht2 : I.terminal 1 ∈ S <;>
    by_cases ht3 : I.terminal 2 ∈ S <;>
    simp [hs,ht1,ht2,ht3,Shape.I,shape,terminalCount,sourceBalance] <;> omega

include d in
/-- Independent route from actual finite cuts through the full-word
model and its symbolic certificates. -/
theorem bound :
    (∑ v ∈ S, absorbedSupply tail head I v) +
      (∑ a ∈ inCut tail head S, X.undiscountedLower a) ≤
      ∑ a ∈ outCut tail head S, (upper X cap a).getD 0 := by
  have hn := mt d.violation_iff.mpr (d.full.safe d.valid)
  omega

end Cut
end
end Msverify.K3.Q1.Word
