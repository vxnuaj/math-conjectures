/-
From slot words to complete compressed lists. Preserve raw integer
balance and designated-letter count, then compute the exact gap costs.
-/
import Msverify.K3.Q1.BlockRows

namespace Msverify.K3.Q1.Word
noncomputable section

variable {A : Type*}

def number (l : Exits A) (k : ExitKind) : ℕ := (l.map Prod.snd).count k
def gapUnits (l : Exits A) := number l .thin + 2 * number l .mid + number l .star

def sxGap (l : Exits A) : S2XGap := ⟨number l .thin, number l .mid⟩
def pcGap (l : Exits A) : PC1Gap :=
  ⟨number l .thin, number l .mid, decide (number l .star ≠ 0)⟩

def sxStep (b : Block A) : S2XOrderedStep := ⟨sxGap b.gap, run b.entries, target_pos b⟩
def pcStep (b : Block A) : PC1OrderedStep := ⟨pcGap b.gap, run b.entries, target_pos b⟩

theorem gapUnits_pos {l : Exits A} (hl : l ≠ []) : 1 ≤ gapUnits l := by
  obtain ⟨⟨a,k⟩,l,rfl⟩ := List.exists_cons_of_ne_nil hl
  cases k <;> simp [gapUnits, number] <;> omega

theorem costs_by_kind (l : Exits A) (f : ExitKind → ℝ) :
    (l.map (fun e => f e.2)).sum =
    number l .thin * f .thin + number l .mid * f .mid + number l .star * f .star := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    obtain ⟨a,k⟩ := a
    rw [List.map_cons, List.sum_cons, ih]
    cases k <;> simp [number] <;> ring

theorem sx_gap_eq (p : Parameters) {l : Exits A} (h : number l .star = 0) :
    (sxGap l).raw = gapUnits l ∧
    (sxGap l).adjusted p = ordinaryCost p false l := by
  constructor
  · simp [S2XGap.raw, sxGap, gapUnits, h]
  · unfold ordinaryCost
    rw [costs_by_kind l (ExitKind.cost p false)]
    simp [sxGap, S2XGap.adjusted, h, ExitKind.cost]
    ring

theorem pc_gap_eq (p : Parameters) {l : Exits A} (h : number l .star ≤ 1) :
    (pcGap l).raw = gapUnits l ∧
    (pcGap l).ordinaryCost p = ordinaryCost p true l ∧
    (pcGap l).openCost p = threadCost p true l := by
  unfold ordinaryCost threadCost
  rw [costs_by_kind l (ExitKind.cost p true),
    costs_by_kind l (fun e => ExitKind.cost p true e + p.beta * e.thirdCap)]
  have hz : number l .star = 0 ∨ number l .star = 1 := by omega
  rcases hz with hz | hz <;>
    simp [pcGap, PC1Gap.raw, gapUnits, PC1Gap.openCost, PC1Gap.ordinaryCost,
      hz, ExitKind.cost, ExitKind.thirdCap] <;>
    constructor <;> ring

def starCount (bs : List (Block A)) := (bs.map fun b => number b.gap .star).sum
def rawChange (b : Block A) : ℤ := (run b.entries).target - (gapUnits b.gap : ℤ)

@[simp] theorem star_append (l r : List (Block A)) :
    starCount (l ++ r) = starCount l + starCount r := by simp [starCount]

@[simp] theorem star_cons (b : Block A) (l : List (Block A)) :
    starCount (b::l) = number b.gap .star + starCount l := by simp [starCount]

theorem pc_seen (l : List (Block A)) :
    pc1StarSeen (l.map pcStep) = false ↔ starCount l = 0 := by
  induction l with
  | nil => simp [starCount, pc1StarSeen]
  | cons b l ih =>
    simp only [List.map_cons, pc1StarSeen, List.any_cons, Bool.or_eq_false_iff,
      star_cons, Nat.add_eq_zero_iff]
    change ((pcGap b.gap).star = false ∧ pc1StarSeen (l.map pcStep) = false) ↔ _
    simp [pcGap, ih]

theorem gap_symbols (l : Exits A) :
    ((extGap l).map atomRaw).sum = -(gapUnits l : ℤ) ∧
    ((extGap l).map atomStars).sum = number l .star := by
  induction l with
  | nil => simp [extGap, gapUnits, number]
  | cons e l ih =>
    obtain ⟨a,k⟩ := e
    change (atomRaw (.exit (a,k)) + ((extGap l).map atomRaw).sum = _) ∧
      (atomStars (.exit (a,k)) + ((extGap l).map atomStars).sum = _)
    rw [ih.1, ih.2]
    cases k <;> simp [gapUnits, number, atomRaw, atomStars, ExitKind.units] <;> omega

theorem run_symbols (l : Entries A) :
    ((ent l).map atomRaw).sum = ((run l).target : ℤ) ∧
    ((ent l).map atomStars).sum = 0 := by
  induction l with
  | nil => simp [ent, run, RunCounts.target]
  | cons e l ih =>
    obtain ⟨a,k⟩ := e
    change (atomRaw (.entry (a,k)) + ((ent l).map atomRaw).sum = _) ∧
      (atomStars (.entry (a,k)) + ((ent l).map atomStars).sum = _)
    rw [ih.1, ih.2, target_cons]
    simp [atomRaw, atomStars]

theorem part_symbols (bs : List (Block A)) :
    ((part bs).map atomRaw).sum = (bs.map rawChange).sum ∧
    ((part bs).map atomStars).sum = starCount bs := by
  induction bs with
  | nil => simp [part,starCount]
  | cons b bs ih =>
    rw [part_cons]
    simp only [List.map_append, List.sum_append, (gap_symbols b.gap).1,
      (gap_symbols b.gap).2, (run_symbols b.entries).1, (run_symbols b.entries).2,
      ih.1, ih.2, List.map_cons, List.sum_cons, star_cons, rawChange]
    constructor <;> omega

theorem retained_symbols (l : List (Slot A)) :
    ((l.filterMap keep).map atomRaw).sum = (l.map raw).sum ∧
    ((l.filterMap keep).map atomStars).sum = (l.map stars).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    cases t <;> simp [keep, raw, stars] at ih ⊢ <;> exact ih

namespace Shape

structure Pack (w : Shape A) where
  blocks : List (Block A)
  tail : Exits A
  expands : w.retained = part blocks ++ extGap tail
  separated : RunCompression.separated blocks

def pack (w : Shape A) : Pack w where
  blocks := (compress w.retained).blocks
  tail := (compress w.retained).trailing
  expands := (compress_expand w.retained).symm
  separated := compress_separated w.retained

namespace Pack

variable {w : Shape A} (d : Pack w)

theorem star_eq : w.nstar = starCount d.blocks + number d.tail .star := by
  change (w.word.map stars).sum = _
  rw [← (retained_symbols w.word).2]
  change (w.retained.map atomStars).sum = _
  rw [d.expands, List.map_append, List.sum_append,
    (part_symbols d.blocks).2, (gap_symbols d.tail).2]

theorem raw_eq : w.balance = (d.blocks.map rawChange).sum - (gapUnits d.tail : ℤ) := by
  change (w.word.map raw).sum = _
  rw [← (retained_symbols w.word).1]
  change (w.retained.map atomRaw).sum = _
  rw [d.expands, List.map_append, List.sum_append,
    (part_symbols d.blocks).1, (gap_symbols d.tail).1]
  ring

theorem star_bound {l : List (Block A)} (h : ListInfix l d.blocks) :
    starCount l ≤ w.nstar := by
  obtain ⟨u,v,h⟩ := h
  rw [d.star_eq,h,star_append,star_append]
  omega

theorem star_single {b : Block A} (hb : b ∈ d.blocks) :
    number b.gap .star ≤ w.nstar := by
  obtain ⟨u,v,h⟩ := List.append_of_mem hb
  rw [d.star_eq,h,star_append,star_cons]
  omega

theorem part_pre {l : List (Block A)} (h : ListPrefix l d.blocks) :
    ListPrefix (part l) w.retained := by
  obtain ⟨r,h⟩ := h
  exact ⟨part r ++ extGap d.tail, by rw [d.expands,h,part_append,List.append_assoc]⟩

theorem segment_in {l : List (Block A)} (h : ListInfix l d.blocks) (hl : l ≠ []) :
    ListInfix (segment l) w.retained := by
  obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨u,v,h⟩ := h
  exact ⟨part u ++ extGap b.gap, part v ++ extGap d.tail,
    by simp only [d.expands,h,part_append,part_cons,segment,List.append_assoc]⟩

theorem segment_last {l : List (Block A)} (h : ListSuffix l d.blocks) (hl : l ≠ []) :
    ListSuffix (segment l ++ extGap d.tail) w.retained := by
  obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨u,h⟩ := h
  exact ⟨part u ++ extGap b.gap,
    by simp only [d.expands,h,part_append,part_cons,segment,List.append_assoc]⟩

theorem tail_in : ListInfix (extGap d.tail) w.retained :=
  ⟨part d.blocks, [], by simp [d.expands]⟩

theorem all_blocks : ListInfix (part d.blocks) w.retained :=
  ⟨[], extGap d.tail, by simp [d.expands]⟩

end Pack
end Shape
end
end Msverify.K3.Q1.Word
