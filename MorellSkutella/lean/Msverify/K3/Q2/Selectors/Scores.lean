/-
Scale all objective values to integers. The final counts use the real
objective and the actual set of integer carriers, including all ties.
-/
import Msverify.K3.Q2.Selectors.Geometry

namespace Msverify.K3.Q2.Selectors

open FixedCarrier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

def Optimal (X : K3FractionalFlow tail head I) (cost : (A → ℤ) → ℝ) (N : A → ℤ) : Prop :=
  Cap X N ∧ ∀ M, Cap X M → cost N ≤ cost M

def LexOptimal (X : K3FractionalFlow tail head I) (N : A → ℤ) : Prop :=
  Optimal X (fun M => (phi X M : ℝ)) N ∧
    ∀ M, Cap X M → phi X M = phi X N → omegaScore X M ≤ omegaScore X N

structure Report (X : K3FractionalFlow tail head I) (cost : (A → ℤ) → ℝ)
    (v : ℝ) (n g b : ℕ) : Prop where
  attained : ∃ N, Cap X N ∧ cost N = v
  bound : ∀ N, Cap X N → v ≤ cost N
  count : Nat.card {N // Optimal X cost N} = n
  good : Nat.card {N // Optimal X cost N ∧ Label X N} = g
  bad : Nat.card {N // Optimal X cost N ∧ ¬Label X N} = b
  finite : Finite {N // Optimal X cost N}

namespace Report

variable {X : K3FractionalFlow tail head I} {cost : (A → ℤ) → ℝ}
  {v : ℝ} {n g b : ℕ}

omit [Fintype V] in
theorem optimal_iff (h : Report X cost v n g b) (N : A → ℤ) :
    Optimal X cost N ↔ Cap X N ∧ cost N = v := by
  obtain ⟨M, hM, he⟩ := h.attained
  exact ⟨fun hh => ⟨hh.1, le_antisymm ((hh.2 M hM).trans_eq he) (h.bound N hh.1)⟩,
    fun hh => ⟨hh.1, fun A ha => hh.2.trans_le (h.bound A ha)⟩⟩

omit [Fintype V] in
theorem every_labels (h : Report X cost v n g 0) :
    ∀ N, Optimal X cost N → Label X N := by
  intro N hn
  by_contra hh
  let f : {M // Optimal X cost M ∧ ¬ Label X M} → {M // Optimal X cost M} :=
    fun z => ⟨z.val, z.property.1⟩
  haveI : Finite {M // Optimal X cost M} := h.finite
  haveI : Finite {M // Optimal X cost M ∧ ¬ Label X M} := Finite.of_injective f
    (fun x y he => Subtype.ext (congrArg (fun z : {M // Optimal X cost M} => z.val) he))
  haveI : Nonempty {M // Optimal X cost M ∧ ¬ Label X M} := ⟨⟨N, hn, hh⟩⟩
  exact Nat.card_pos.ne' h.bad

omit [Fintype V] in
theorem none_labels (h : Report X cost v n 0 b) :
    ¬ ∃ N, Optimal X cost N ∧ Label X N := by
  rintro ⟨N, hn, hh⟩
  let f : {M // Optimal X cost M ∧ Label X M} → {M // Optimal X cost M} :=
    fun z => ⟨z.val, z.property.1⟩
  haveI : Finite {M // Optimal X cost M} := h.finite
  haveI : Finite {M // Optimal X cost M ∧ Label X M} := Finite.of_injective f
    (fun x y he => Subtype.ext (congrArg (fun z : {M // Optimal X cost M} => z.val) he))
  haveI : Nonempty {M // Optimal X cost M ∧ Label X M} := ⟨⟨N, hn, hh⟩⟩
  exact Nat.card_pos.ne' h.good

omit [Fintype V] in
theorem some_labels (h : Report X cost v n g b) (hg : 0 < g) :
    ∃ N, Optimal X cost N ∧ Label X N := by
  have hp := h.good.symm ▸ hg
  obtain ⟨⟨N, hh⟩⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨N, hh⟩

end Report

namespace Sample

variable (G : Sample V A) (N : A → ℤ)

def low (a : A) : ℤ := if a ∈ G.rules.mid then max (N a - 1) 0 else 0

def doubleCount : ℤ := (G.arcs.map (G.low N)).sum

def redNum : ℤ :=
  (G.arcs.map (fun a => G.u 2 a * (1 - labelUpper N a) +
    (G.D - G.u 2 a) * G.low N a)).sum

def totalNum : ℤ :=
  (G.arcs.map (fun a => |G.D * N a - G.normalized a|)).sum

def overlapNum : ℤ :=
  (G.arcs.map (fun a => G.u 2 a * (labelUpper N a + G.low N a))).sum

variable {G N}

namespace Sound

omit [Fintype V] in
theorem low_eq (h : G.Sound) (N : A → ℤ) (a : A) :
    G.low N a = labelLower h.X N a := by
  unfold low labelLower
  by_cases ha : a ∈ G.rules.mid
  · simp [h.mid_eq, Crossing.Rules.M, ha]
  · simp [h.mid_eq, Crossing.Rules.M, ha]

omit [Fintype V] in
theorem sum_eq (h : G.Sound) (f : A → ℤ) :
    ((G.arcs.map f).sum : ℤ) = ∑ a, f a := by
  have hall : G.arcs.toFinset = Finset.univ := by ext a; simp [h.all]
  rw [← List.sum_toFinset f h.nodup, hall]

omit [Fintype V] in
theorem double_eq (h : G.Sound) (N : A → ℤ) :
    G.doubleCount N = phi h.X N := by
  rw [doubleCount, h.sum_eq, phi]
  exact Finset.sum_congr rfl (fun a _ => h.low_eq N a)

omit [Fintype V] in
theorem red_eq (h : G.Sound) (N : A → ℤ) :
    (G.redNum N : ℝ) = (G.D : ℝ) * redDistance h.X N := by
  rw [redNum, h.sum_eq, redDistance, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h.low_eq, h.normalized_eq]
  push_cast
  field_simp [h.Dpos.ne']

omit [Fintype V] in
theorem total_eq (h : G.Sound) (N : A → ℤ) :
    (G.totalNum N : ℝ) = (G.D : ℝ) * aggregateDistance h.X N := by
  rw [totalNum, h.sum_eq, aggregateDistance, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h.normalized_eq, h.normalized_eq, h.normalized_eq]
  unfold normalized
  push_cast
  conv_rhs =>
    lhs
    rw [← abs_of_pos h.Dpos]
  rw [← abs_mul]
  congr 1
  field_simp [h.Dpos.ne']

omit [Fintype V] in
theorem overlap_eq (h : G.Sound) (N : A → ℤ) :
    (G.overlapNum N : ℝ) = (G.D : ℝ) * omegaScore h.X N := by
  rw [overlapNum, h.sum_eq, omegaScore, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h.low_eq, h.normalized_eq]
  push_cast
  field_simp [h.Dpos.ne']

end Sound

/-- A purely integer test over the previously certified inventory. -/
structure Checked (G : Sample V A) (w : Inventory A) (score : (A → ℤ) → ℤ)
    (v : ℤ) (n g b : ℕ) : Prop where
  attained : ∃ N ∈ w.vectors, score N = v
  bound : ∀ N ∈ w.vectors, v ≤ score N
  count : w.vectors.countP (fun N => decide (score N = v)) = n
  good : w.vectors.countP
    (fun N => decide (score N = v) && decide (G.key N ∈ w.labelled)) = g
  bad : w.vectors.countP
    (fun N => decide (score N = v) && decide (G.key N ∉ w.labelled)) = b

variable {w : Inventory A} {score : (A → ℤ) → ℤ} {v : ℤ} {n g b : ℕ}

theorem Checked.report (ht : Checked G w score v n g b)
    (hc : G.Complete w) (h : G.Sound) {cost : (A → ℤ) → ℝ}
    {D : ℝ} (hD : 0 < D) (he : ∀ N, (score N : ℝ) = D * cost N) :
    Report h.X cost ((v : ℝ)/D) n g b := by
  have hmem := hc.mem_vectors h
  have heq (N : A → ℤ) : score N = v ↔ cost N = (v : ℝ)/D := by
    rw [← Int.cast_inj (α := ℝ), he, eq_div_iff hD.ne', mul_comm D]
  have hbound (N : A → ℤ) (hN : Cap h.X N) : (v : ℝ)/D ≤ cost N := by
    rw [div_le_iff₀ hD, mul_comm _ D, ← he]
    exact_mod_cast ht.bound N ((hmem N).mpr hN)
  obtain ⟨M, hM, hm⟩ := ht.attained
  have hM' := (hmem M).mp hM
  have hop (N : A → ℤ) : Optimal h.X cost N ↔ Cap h.X N ∧ score N = v := by
    rw [heq]
    exact ⟨fun H => ⟨H.1, le_antisymm ((H.2 M hM').trans_eq ((heq M).mp hm))
      (hbound N H.1)⟩, fun H => ⟨H.1, fun L hL => H.2.trans_le (hbound L hL)⟩⟩
  refine ⟨⟨M, hM', (heq M).mp hm⟩, hbound, ?_, ?_, ?_, ?_⟩
  · simp_rw [hop]
    exact (hc.count h (fun N => score N = v) (fun N => decide (score N = v)) (fun _ _ => by simp)).trans ht.count
  · simp_rw [hop, and_assoc]
    refine (hc.count h (fun N => score N = v ∧ Label h.X N)
      (fun N => decide (score N = v) && decide (G.key N ∈ w.labelled)) ?_).trans ht.good
    intro N _
    simp [hc.mem_good h]
  · simp_rw [hop, and_assoc]
    refine (hc.count h (fun N => score N = v ∧ ¬ Label h.X N)
      (fun N => decide (score N = v) && decide (G.key N ∉ w.labelled)) ?_).trans ht.bad
    intro N _
    simp [hc.mem_good h]
  · classical
    let f : {N // Optimal h.X cost N} → ↥w.vectors.toFinset :=
      fun N => ⟨N.val, List.mem_toFinset.mpr ((hmem N.val).mpr N.property.1)⟩
    exact Finite.of_injective f (fun x y hxy =>
      Subtype.ext (congrArg (fun z : ↥w.vectors.toFinset => z.val) hxy))

end Sample

end Msverify.K3.Q2.Selectors
