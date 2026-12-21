/- F12–14. Prefix and interval consequences preserved from the historical ordered
   model. They are not a proof of the global selection problem. See Intervals.md. -/
import Msverify.Foundations.Certificates

namespace Msverify.Intervals

variable {A J : Type*} {E O : Finset A} {pos : A → ℕ}
variable {w : A → ℝ} {d b : ℝ}

def before (w : A → ℝ) (pos : A → ℕ) (E : Finset A) (r : ℕ) : ℝ :=
  ∑ a ∈ E.filter (fun a => pos a < r), w a

def through (w : A → ℝ) (pos : A → ℕ) (E : Finset A) (r : ℕ) : ℝ :=
  ∑ a ∈ E.filter (fun a => pos a ≤ r), w a

/-- b is the initial outside mass, d the total mass. -/
structure Prefix (w : A → ℝ) (pos : A → ℕ) (E O : Finset A) (d b : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  enter : ∀ r, through w pos E r ≤ b + before w pos O r
  leave : ∀ r, through w pos O r ≤ d - b + before w pos E r

theorem before_le (hw : ∀ a, 0 ≤ w a) (pos : A → ℕ) (E : Finset A) (r : ℕ) :
    before w pos E r ≤ through w pos E r := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨h,k⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h,k.le⟩
  · exact fun a _ _ => hw a

theorem Prefix.buffer (h : Prefix w pos E O d b) (r : ℕ) :
    0 ≤ b + through w pos O r - through w pos E r ∧
    b + through w pos O r - through w pos E r ≤ d := by
  constructor
  · linarith [h.enter r, before_le h.nn pos O r]
  · linarith [h.leave r, before_le h.nn pos E r]

theorem Prefix.initial (h : Prefix w pos E O d b) (r : ℕ) :
    max 0 (through w pos E r - b) ≤ before w pos O r := by
  refine max_le ?_ ?_
  · exact Finset.sum_nonneg (fun i _ => h.nn i)
  linarith [h.enter r]

def entries (w : A → ℝ) (pos : A → ℕ) (E : Finset A) (l r : ℕ) : ℝ :=
  ∑ a ∈ E.filter (fun a => l ≤ pos a ∧ pos a ≤ r), w a

def exits (w : A → ℝ) (pos : A → ℕ) (O : Finset A) (l r : ℕ) : ℝ :=
  ∑ a ∈ O.filter (fun a => l < pos a ∧ pos a < r), w a

theorem entry_split (w : A → ℝ) (pos : A → ℕ) (E : Finset A) {l r : ℕ} (hl : l ≤ r) :
    through w pos E r = before w pos E l + entries w pos E l r := by
  unfold through before entries
  rw [← Finset.sum_filter_add_sum_filter_not (s := E.filter (fun a => pos a ≤ r))
    (p := fun a => pos a < l)]
  simp only [Finset.filter_filter]
  congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext a <;>
    by_cases ha : a ∈ E <;> simp [ha] <;> omega

theorem exit_split (w : A → ℝ) (pos : A → ℕ) (O : Finset A) {l r : ℕ} (hl : l < r) :
    before w pos O r = through w pos O l + exits w pos O l r := by
  unfold before through exits
  rw [← Finset.sum_filter_add_sum_filter_not (s := O.filter (fun a => pos a < r))
    (p := fun a => pos a ≤ l)]
  simp only [Finset.filter_filter]
  congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext a <;>
    by_cases ha : a ∈ O <;> simp [ha] <;> omega

theorem Prefix.gap (h : Prefix w pos E O d b) {l r : ℕ} (hl : l < r) :
    max 0 (entries w pos E l r - d) ≤ exits w pos O l r := by
  refine max_le ?_ ?_
  · exact Finset.sum_nonneg (fun i _ => h.nn i)
  linarith [h.enter r, h.leave l, entry_split w pos E hl.le, exit_split w pos O hl]

theorem Prefix.pair (h : Prefix w pos E O d b) {e f : A} (he : e ∈ E) (hf : f ∈ E)
    (hl : pos e < pos f) :
    max 0 (w e + w f - d) ≤ exits w pos O (pos e) (pos f) := by
  classical
  have sub : ({e, f} : Finset A) ⊆ E.filter (fun a => pos e ≤ pos a ∧ pos a ≤ pos f) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [he,hf,hl.le]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h.nn i)
  rw [Finset.sum_pair (show e ≠ f from ne_of_apply_ne pos hl.ne)] at hle
  exact (max_le_max le_rfl (sub_le_sub_right hle d)).trans (h.gap hl)

theorem Prefix.group_gap (U : Finset J) {y : J → A → ℝ} {D B : J → ℝ}
    (h : ∀ i ∈ U, Prefix (y i) pos E O (D i) (B i)) {l r : ℕ} (hl : l < r) :
    (∑ i ∈ U, max 0 (entries (y i) pos E l r - D i)) ≤
      ∑ i ∈ U, exits (y i) pos O l r :=
  Finset.sum_le_sum fun i hi => (h i hi).gap hl

theorem Prefix.exit_le (h : Prefix w pos E O d b) {a : A} (ha : a ∈ O) : w a ≤ d := by
  have hsum := entry_split w pos O (le_refl (pos a))
  have hsingle : w a ≤ entries w pos O (pos a) (pos a) :=
    Finset.single_le_sum (fun i _ => h.nn i) (Finset.mem_filter.mpr ⟨ha,le_rfl,le_rfl⟩)
  linarith [h.leave (pos a), h.enter (pos a), before_le h.nn pos E (pos a)]

theorem Prefix.cascade (h : Prefix w pos E O d d) (r : ℕ) :
    through w pos E r ≤ d * (1 + ((O.filter (fun a => pos a < r)).card : ℝ)) := by
  have hb : before w pos O r ≤ ∑ _a ∈ O.filter (fun a => pos a < r), d :=
    Finset.sum_le_sum fun _ ha => h.exit_le (Finset.mem_filter.mp ha).1
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  nlinarith [h.enter r]

theorem Prefix.pump (U : Finset J) {y : J → A → ℝ} {D B : J → ℝ}
    (h : ∀ i ∈ U, Prefix (y i) pos E O (D i) (B i))
    (limit : A → ℝ) (hlimit : ∀ a ∈ O, ∑ i ∈ U, y i a < limit a) (r : ℕ) :
    (∑ i ∈ U, through (y i) pos E r) ≤ (∑ i ∈ U, B i) +
      ∑ a ∈ O.filter (fun a => pos a < r), limit a := by
  have hs := Finset.sum_le_sum (s := U) (fun i hi => (h i hi).enter r)
  rw [Finset.sum_add_distrib] at hs
  apply hs.trans
  apply add_le_add_right
  unfold before
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a ha => (hlimit a (Finset.mem_filter.mp ha).1).le

section Graph
variable {V : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

theorem graph (X : K3FractionalFlow tail head I) :
    ∃ pos : A → ℕ, Function.Injective pos ∧ IsTopologicalArcPosition tail head pos ∧
      ∀ i (S : Finset V), Prefix (X.commodity i) pos (inCut tail head S) (outCut tail head S)
        (I.demand i) (if I.source ∈ S then 0 else I.demand i) := by
  obtain ⟨p,hi,ht,h⟩ := X.all_prefixes
  refine ⟨p,hi,ht,fun i S => ⟨X.nonneg i, fun r => ?_,fun r => ?_⟩⟩
  · by_cases hs : I.source ∈ S
    · rw [if_pos hs,zero_add]
      exact ((h i S r).2 hs).1
    · rw [if_neg hs]
      exact ((h i S r).1 hs).1
  · by_cases hs : I.source ∈ S
    · rw [if_pos hs,sub_zero]
      exact ((h i S r).2 hs).2
    · rw [if_neg hs,sub_self,zero_add]
      exact ((h i S r).1 hs).2
end Graph

end Msverify.Intervals
