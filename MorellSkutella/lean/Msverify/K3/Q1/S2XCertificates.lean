/-
Exact S2X profile. For any violating shape an aligned frame has
positive surplus. In the all-inside case it can be chosen internal.
This is purely combinatorial and does not use feasibility of the rows.
-/
import Msverify.K3.Q1.WordCounts
import Msverify.K3.Q1.Residual

namespace Msverify.K3.Q1.Word
noncomputable section

variable {A : Type*}

theorem sx_prefix_eq (p : Parameters) {l : List (Block A)} (h : starCount l = 0) :
    s2xPrefixScore p (l.map sxStep) = (l.map (increment p false)).sum := by
  unfold s2xPrefixScore
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  obtain ⟨u,v,hl⟩ := List.append_of_mem hb
  rw [hl, star_append, star_cons] at h
  have hz : number b.gap .star = 0 := by omega
  simp [sxStep, S2XOrderedStep.increment, increment, (sx_gap_eq p hz).2]

theorem sx_internal_eq (p : Parameters) {l : List (Block A)} (h : starCount l = 0) :
    s2xInternalScore p (l.map sxStep) = internalScore p false l := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [star_cons] at h
    exact congrArg ((run b.entries).ordinaryScore p + ·)
      (sx_prefix_eq p (l := l) (by omega))

theorem sx_raw_eq (p : Parameters) {l : List (Block A)} (h : starCount l = 0) :
    s2xRawIncrement (l.map sxStep) = (l.map rawChange).sum := by
  unfold s2xRawIncrement
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  obtain ⟨u,v,hl⟩ := List.append_of_mem hb
  rw [hl, star_append, star_cons] at h
  have hz : number b.gap .star = 0 := by omega
  simp [sxStep, S2XOrderedStep.rawIncrement, rawChange, (sx_gap_eq p hz).1]

theorem ordinaryCost_nonneg (p : Parameters) (pc : Bool) (l : Exits A) :
    0 ≤ ordinaryCost p pc l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨⟨a,e⟩,_,rfl⟩ := List.mem_map.mp hx
  cases e <;> cases pc <;> simp [ExitKind.cost] <;> linarith [p.beta_pos]

theorem drop_initial (p : Parameters) (pc : Bool) (l : List (Block A)) :
    (l.map (increment p pc)).sum ≤ internalScore p pc l := by
  cases l with
  | nil => exact le_rfl
  | cons b l =>
    simp only [List.map_cons, List.sum_cons, increment, internalScore]
    linarith [ordinaryCost_nonneg p pc b.gap]

namespace Shape

variable {w : Shape A}

namespace Pack

def sxFrames (d : Pack w) : Prop :=
  (∃ l, ListPrefix l d.blocks ∧ w.p.C < sourceLevel w.p w.src +
    (l.map (increment w.p w.pc)).sum) ∨
  (∃ l, ListInfix l d.blocks ∧ l ≠ [] ∧ w.p.C < internalScore w.p w.pc l) ∨
  (w.H < sourceLevel w.p w.src + (d.blocks.map (increment w.p w.pc)).sum -
    ordinaryCost w.p w.pc d.tail) ∨
  (∃ l, ListSuffix l d.blocks ∧ l ≠ [] ∧
    w.H < internalScore w.p w.pc l - ordinaryCost w.p w.pc d.tail)

/-- Q1-18 coverage by actual frames on the original maximal-run partition. -/
theorem sx_coverage (d : Pack w) (hm : w.pc = false) (hv : w.valid)
    (hc : w.violation) : d.sxFrames := by
  have hz : w.nstar = 0 := by simpa [valid,hm] using hv
  rw [d.star_eq] at hz
  obtain ⟨hb,ht⟩ := Nat.add_eq_zero_iff.mp hz
  have hgap := sx_gap_eq w.p ht
  by_contra hn
  unfold sxFrames at hn
  rw [hm] at hn
  push Not at hn
  obtain ⟨hp,hi,hg,hs⟩ := hn
  apply Residual.sx_impossible w.p
  refine { sourceInside := w.src, terminal1Inside := w.term 0, terminal2Inside := w.term 1,
           terminal3Inside := w.term 2, steps := d.blocks.map sxStep, trailing := sxGap d.tail,
           separated := ?_, prefix_bound := ?_, internal_bound := ?_, global_bound := ?_,
           suffix_bound := ?_, violation := ?_ }
  · intro pre b post h hne
    obtain ⟨l,x,r,hsplit,rfl,rfl,rfl⟩ := ListMapping.cons_split_preimage sxStep h
    have hn := separated_of_split d.separated hsplit (by simpa using hne)
    rw [hsplit,star_append,star_cons] at hb
    have hz' : number x.gap .star = 0 := by omega
    change 1 ≤ (sxGap x.gap).raw
    rw [(sx_gap_eq w.p hz').1]
    exact gapUnits_pos hn
  · intro p h
    obtain ⟨l,hl,rfl⟩ := ListMapping.prefix_preimage sxStep h
    have hz' : starCount l = 0 := by
      obtain ⟨r,he⟩ := hl
      rw [he,star_append] at hb
      omega
    rw [sx_prefix_eq w.p hz']
    exact hp l hl
  · intro v h hn
    obtain ⟨l,hl,rfl⟩ := ListMapping.infix_preimage sxStep h
    have hz' : starCount l = 0 := by
      obtain ⟨u,v,he⟩ := hl
      rw [he,star_append,star_append] at hb
      omega
    rw [sx_internal_eq w.p hz']
    exact hi l hl (by simpa using hn)
  · rw [sx_prefix_eq w.p hb,hgap.2]
    exact hg
  · intro v h hn
    obtain ⟨l,hl,rfl⟩ := ListMapping.suffix_preimage sxStep h
    have hz' : starCount l = 0 := by
      obtain ⟨r,he⟩ := hl
      rw [he,star_append] at hb
      omega
    rw [sx_internal_eq w.p hz',hgap.2]
    exact hs l hl (by simpa using hn)
  · unfold violation at hc
    rw [d.raw_eq] at hc
    rw [sx_raw_eq w.p hb, hgap.1]
    rw [← add_sub_assoc] at hc
    exact hc

theorem prefix_ordinary (d : Pack w) {l} (hl : ListPrefix l d.blocks) :
    w.Ordinary (part l) (l.map (increment w.p w.pc)).sum := by
  obtain ⟨r,h⟩ := d.part_pre hl
  exact (part_rows (w := w) (l := l) ⟨[],r,by simpa using h⟩).1

theorem suffix_ordinary (d : Pack w) {l} (hl : ListSuffix l d.blocks) (hn : l ≠ []) :
    w.Ordinary (segment l ++ extGap d.tail)
      (internalScore w.p w.pc l - ordinaryCost w.p w.pc d.tail) := by
  obtain ⟨r,h⟩ := hl
  have hi := d.segment_in (l := l) ⟨r,[],by simpa using h⟩ hn
  exact (segment_rows hi).add (exit_rows d.tail_in).1

theorem whole_ordinary (d : Pack w) :
    w.Ordinary w.retained
      ((d.blocks.map (increment w.p w.pc)).sum - ordinaryCost w.p w.pc d.tail) := by
  have h := (part_rows d.all_blocks).1.add (exit_rows d.tail_in).1
  rw [← d.expands] at h
  exact h

theorem sxFrames.certificate {d : Pack w} (hs : d.sxFrames) : w.certificate := by
  rcases hs with ⟨l,hl,h⟩ | ⟨l,hl,hn,h⟩ | h | ⟨l,hl,hn,h⟩
  · exact ⟨_, sub_neg.mpr h, (d.prefix_ordinary hl).pre (d.part_pre hl)⟩
  · have hi := d.segment_in hl hn
    exact ⟨_, sub_neg.mpr h, (segment_rows hi).internal hi⟩
  · exact ⟨_, sub_neg.mpr (by linarith : w.H < sourceLevel w.p w.src +
      ((d.blocks.map (increment w.p w.pc)).sum - ordinaryCost w.p w.pc d.tail)),
      d.whole_ordinary.whole⟩
  · exact ⟨_, sub_neg.mpr h, (d.suffix_ordinary hl hn).last (d.segment_last hl hn)⟩

/-- Q1-14. All terminals inside, source outside. An actual nonempty
interval of runs exceeds C, with precisely C minus score as the
constant of the associated linear combination. -/
theorem inside_window (d : Pack w) (hm : w.pc = false) (hv : w.valid)
    (hs : w.src = false) (ht : ∀ i, w.term i = true) (h : 4 ≤ w.balance) :
    ∃ l, ListInfix l d.blocks ∧ l ≠ [] ∧ w.p.C < internalScore w.p w.pc l ∧
      w.Mix (fun _ => w.p.C - internalScore w.p w.pc l) := by
  have hc : w.violation := by
    norm_num [violation, sourceBalance, I, terminalCount, hs, ht]
    exact h
  have hh : w.H = w.p.C := by
    simp [H, terminalWeight, Parameters.C, ht]
    ring
  have hz : sourceLevel w.p w.src = 0 := by simp [sourceLevel,hs]
  have hp : 0 < w.p.C := by
    unfold Parameters.C
    linarith [w.p.alpha_pos, w.p.beta_pos]
  have hi : ∃ l, ListInfix l d.blocks ∧ w.p.C < internalScore w.p w.pc l := by
    have hg := ordinaryCost_nonneg w.p w.pc d.tail
    rcases d.sx_coverage hm hv hc with ⟨l,⟨r,hr⟩,ho⟩ | ⟨l,hl,_,ho⟩ | ho | ⟨l,⟨r,hr⟩,_,ho⟩
    · exact ⟨l,⟨[],r,by simpa using hr⟩,by linarith [drop_initial w.p w.pc l]⟩
    · exact ⟨l,hl,ho⟩
    · exact ⟨d.blocks,⟨[],[],by simp⟩,by linarith [drop_initial w.p w.pc d.blocks]⟩
    · exact ⟨l,⟨r,[],by simpa using hr⟩,by linarith⟩
  obtain ⟨l,hl,ho⟩ := hi
  have hn : l ≠ [] := by
    intro hnil
    rw [hnil,internalScore] at ho
    exact hp.not_ge ho.le
  have hv' := d.segment_in hl hn
  exact ⟨l,hl,hn,ho,(segment_rows hv').internal hv'⟩

end Pack

/-- A symbolic certificate, using no mass feasibility premise. -/
theorem s2x_certificate (hm : w.pc = false) (hv : w.valid)
    (hc : w.violation) : w.certificate :=
  (w.pack.sx_coverage hm hv hc).certificate

/-- Q1-19 for arbitrary D16.1 words. -/
theorem s2x_impossible (hm : w.pc = false) (hv : w.valid)
    (hc : w.violation) (x : Flows A) : ¬ w.Full x :=
  fun h => h.no_certificate (s2x_certificate hm hv hc)

end Shape
end
end Msverify.K3.Q1.Word
