/-
PC1D arbitrary-word certificates. The open suffix can start strictly
after the start of the ordinary part. Star uniqueness is checked on
the uncompressed alphabet.
-/
import Msverify.K3.Q1.S2XCertificates
import Msverify.K3.Q1.ResidualPC1

namespace Msverify.K3.Q1.Word
noncomputable section

variable {A : Type*}

theorem one_per_gap {l : List (Block A)} (h : starCount l ≤ 1) {b} (hb : b ∈ l) :
    number b.gap .star ≤ 1 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hb
  rw [star_append,star_cons] at h
  omega

theorem pc_raw_eq (p : Parameters) {l : List (Block A)} (h : starCount l ≤ 1) :
    pc1RawIncrement (l.map pcStep) = (l.map rawChange).sum := by
  unfold pc1RawIncrement
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  simp [pcStep, PC1OrderedStep.rawIncrement, rawChange, (pc_gap_eq p (one_per_gap h hb)).1]

theorem pc_ordinary_eq (p : Parameters) {l : List (Block A)} (h : starCount l ≤ 1) :
    pc1OrdinaryInternal p (l.map pcStep) = internalScore p true l := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [star_cons] at h
    have hl : starCount l ≤ 1 := by omega
    rw [List.map_cons, pc1OrdinaryInternal, internalScore, List.map_map]
    apply congrArg ((run b.entries).ordinaryScore p + ·)
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [pcStep, PC1OrderedStep.ordinaryIncrement, increment, (pc_gap_eq p
      (one_per_gap hl hx)).2.1]

def initialSegment (l : List (Block A)) (b : Block A) :=
  if l = [] then [] else segment l ++ extGap b.gap

def preOpenScore (p : Parameters) (pc : Bool) (l : List (Block A)) (b : Block A) :=
  internalScore p pc l - (if l = [] then 0 else ordinaryCost p pc b.gap)

def threadScore (p : Parameters) (pc : Bool)
    (l : List (Block A)) (b : Block A) (r : List (Block A)) :=
  preOpenScore p pc l b + (run b.entries).openScore p +
    (r.map (openedInc p pc)).sum

theorem pc_open_eq (p : Parameters) {l r : List (Block A)} {b : Block A}
    (h : starCount (l ++ b :: r) ≤ 1) :
    pc1OpenInternal p (l.map pcStep) (pcStep b) (r.map pcStep) = threadScore p true l b r := by
  rw [star_append,star_cons] at h
  have hl : starCount l ≤ 1 := by omega
  have hr : starCount r ≤ 1 := by omega
  have hb : number b.gap .star ≤ 1 := by omega
  have he : ((r.map pcStep).map (PC1OrderedStep.openIncrement p)).sum =
      (r.map (openedInc p true)).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [pcStep, PC1OrderedStep.openIncrement, openedInc,
      (pc_gap_eq p (one_per_gap hr hx)).2.2]
  rw [pc1OpenInternal, he, pc_ordinary_eq p hl]
  simp [threadScore,preOpenScore,pcStep,(pc_gap_eq p hb).2.1]

theorem split_open_segment (l : List (Block A)) (b : Block A) (r : List (Block A)) :
    segment (l ++ b::r) = initialSegment l b ++ (ent b.entries ++ part r) := by
  cases l <;> simp [initialSegment,segment,part_cons,List.append_assoc]

namespace Shape

variable {w : Shape A}

theorem suffix_in {l : List (Atom A)} (h : ListSuffix l w.retained) :
    ListInfix l w.retained := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,[],by simpa using hu⟩

theorem before_open {l : List (Block A)} {b : Block A}
    (h : ListInfix (initialSegment l b) w.retained) :
    w.Ordinary (initialSegment l b) (preOpenScore w.p w.pc l b) := by
  by_cases hn : l = []
  · simpa [hn,initialSegment,preOpenScore,internalScore] using Ordinary.empty w
  · simp only [initialSegment, preOpenScore, if_neg hn] at h ⊢
    exact (segment_rows (in_left h)).add (exit_rows (in_right h)).1

namespace Pack

theorem open_suffix (d : Pack w) {l r : List (Block A)} {b : Block A}
    (h : ListSuffix (l ++ b :: r) d.blocks) :
    w.Mix (fun _ => pc1ThreadBoundary w.p (w.term 0) (w.term 1) (w.term 2) -
      (threadScore w.p w.pc l b r - threadCost w.p w.pc d.tail)) := by
  have hu := d.segment_last h (by simp)
  rw [split_open_segment, List.append_assoc] at hu
  have hi := suffix_in hu
  have h0 := before_open (in_left hi)
  have h1 := (entry_rows (in_left (in_left (in_right hi)))).2
  have h2 := (part_rows (in_right (in_left (in_right hi)))).2
  have h3 := (exit_rows d.tail_in).2
  apply (h0.thread ((h1.add h2).add h3) hu).congr
  intro y
  unfold threadScore
  ring

def pcFrames (d : Pack w) : Prop :=
  (∃ l, ListInfix l d.blocks ∧ l ≠ [] ∧ w.p.C < internalScore w.p w.pc l) ∨
  (∃ l, ListSuffix l d.blocks ∧ l ≠ [] ∧
    w.H < internalScore w.p w.pc l - ordinaryCost w.p w.pc d.tail) ∨
  (∃ l b r, ListSuffix (l ++ b::r) d.blocks ∧
    pc1ThreadBoundary w.p (w.term 0) (w.term 1) (w.term 2) <
      threadScore w.p w.pc l b r - threadCost w.p w.pc d.tail)

/-- Q1-23 coverage by a single ordinary or terminal-thread frame. -/
theorem pc_coverage (d : Pack w) (hm : w.pc = true) (hv : w.valid)
    (hc : w.violation) : d.pcFrames := by
  obtain ⟨hs,hz⟩ : w.src = false ∧ w.nstar = 1 := by simpa [valid,hm] using hv
  have h := d.star_eq
  have hb : starCount d.blocks ≤ 1 := by omega
  have ht : number d.tail .star ≤ 1 := by omega
  have hgap := pc_gap_eq w.p ht
  by_contra hn
  unfold pcFrames at hn
  rw [hm] at hn
  push Not at hn
  obtain ⟨hi,ho,hr⟩ := hn
  apply Residual.pc_impossible w.p
  refine { terminal1Inside := w.term 0, terminal2Inside := w.term 1,
           terminal3Inside := w.term 2, steps := d.blocks.map pcStep, trailing := pcGap d.tail,
           separated := ?_, unique_star := ?_, trailing_unique := ?_, ordinary_bound := ?_,
           ordinary_terminal_bound := ?_, open_terminal_bound := ?_, violation := ?_ }
  · intro pre b post he hne
    obtain ⟨l,x,r,hsplit,rfl,rfl,rfl⟩ := ListMapping.cons_split_preimage pcStep he
    have hn := separated_of_split d.separated hsplit (by simpa using hne)
    have hx : number x.gap .star ≤ 1 := one_per_gap hb (by rw [hsplit]; simp)
    change 1 ≤ (pcGap x.gap).raw
    rw [(pc_gap_eq w.p hx).1]
    exact gapUnits_pos hn
  · intro pre b post he
    obtain ⟨l,x,r,hsplit,rfl,rfl,rfl⟩ := ListMapping.cons_split_preimage pcStep he
    rw [hsplit, star_append, star_cons] at hb
    simp [pc_seen,pcStep,pcGap]
    omega
  · simp [pc_seen,pcGap]
    omega
  · intro v he hn
    obtain ⟨l,hl,rfl⟩ := ListMapping.infix_preimage pcStep he
    rw [pc_ordinary_eq w.p ((d.star_bound hl).trans hz.le)]
    exact hi l hl (by simpa using hn)
  · intro v he hn
    obtain ⟨l,hl,rfl⟩ := ListMapping.suffix_preimage pcStep he
    have hstar : starCount l ≤ 1 := by
      obtain ⟨u,hu⟩ := hl
      rw [hu,star_append] at hb
      omega
    rw [pc_ordinary_eq w.p hstar,hgap.2.1]
    exact ho l hl (by simpa using hn)
  · intro pre b post he
    obtain ⟨u,hu,hmap⟩ := ListMapping.suffix_preimage pcStep he
    obtain ⟨l,x,r,hsplit,rfl,rfl,rfl⟩ := ListMapping.cons_split_preimage pcStep hmap.symm
    subst u
    have hstar : starCount (l ++ x::r) ≤ 1 := by
      obtain ⟨v,hv⟩ := hu
      rw [hv,star_append] at hb
      omega
    rw [pc_open_eq w.p hstar,hgap.2.2]
    exact hr l x r hu
  · rw [pc_raw_eq w.p hb,hgap.1]
    unfold violation at hc
    rw [d.raw_eq,hs,sourceBalance] at hc
    simpa [I] using hc

theorem pcFrames.certificate {d : Pack w} (hs : d.pcFrames) : w.certificate := by
  rcases hs with ⟨l,hl,hn,h⟩ | ⟨l,hl,hn,h⟩ | ⟨l,b,r,hl,h⟩
  · have hi := d.segment_in hl hn
    exact ⟨_, sub_neg.mpr h, (segment_rows hi).internal hi⟩
  · exact ⟨_, sub_neg.mpr h, (d.suffix_ordinary hl hn).last (d.segment_last hl hn)⟩
  · exact ⟨_, sub_neg.mpr h, d.open_suffix hl⟩

end Pack

theorem pc1_certificate (hm : w.pc = true) (hv : w.valid)
    (hc : w.violation) : w.certificate :=
  (w.pack.pc_coverage hm hv hc).certificate

theorem pc1_impossible (hm : w.pc = true) (hv : w.valid)
    (hc : w.violation) (x : Flows A) : ¬ w.Full x :=
  fun h => h.no_certificate (pc1_certificate hm hv hc)

theorem certificate_of_violation (hv : w.valid) (hc : w.violation) : w.certificate := by
  cases h : w.pc
  · exact s2x_certificate h hv hc
  · exact pc1_certificate h hv hc

theorem Full.safe {x : Flows A} (h : w.Full x) (hv : w.valid) : ¬ w.violation :=
  fun hc => h.no_certificate (certificate_of_violation hv hc)

end Shape
end
end Msverify.K3.Q1.Word
