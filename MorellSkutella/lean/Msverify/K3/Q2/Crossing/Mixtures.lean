/-
Rational path weights with a positive common denominator induce the
specified real flows. All row comparisons reduce to integer comparisons.
-/
import Msverify.K3.Q2.Crossing.Enumeration

namespace Msverify.K3.Q2.Crossing

open JointFractional

variable {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : Fin 3 → V} {tab : V → List (List A)}

abbrev Mixture (A : Type*) := List (ℕ × List A)

def weight (w : Mixture A) : ℕ := (w.map Prod.fst).sum

def mass (w : Mixture A) (a : A) : ℤ :=
  (w.map (fun z => (z.1 : ℤ) * bit z.2 a)).sum

noncomputable def scaled (D : ℕ) (w : Mixture A) (a : A) : ℝ := (mass w a : ℝ) / D

private theorem Table.mass_flow (h : Table tail head s t tab) {i : Fin 3} {w : Mixture A}
    (hw : ∀ z ∈ w, z.2 ∈ tab (t i)) :
    RealSTFlow tail head s (t i) (weight w : ℝ) (fun a => (mass w a : ℝ)) := by
  induction w with
  | nil =>
    constructor
    · simp [mass]
    · intro v
      simp [weight, mass, div, realEndpointBalance]
  | cons z w ih =>
    obtain ⟨k, l⟩ := z
    obtain ⟨p, he⟩ := h.path (i := i) (hw (k,l) (by simp))
    change p.arcs = l at he
    subst l
    have hr := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    have hp : RealSTFlow tail head s (t i) 1 (fun a => (p.flow a : ℝ)) :=
      ⟨fun a => by dsimp; exact_mod_cast p.flow_nonneg a, p.real_div_flow⟩
    have hk := hp.scale tail head (show 0 ≤ (k : ℝ) by positivity)
    have heq (a : A) : (mass ((k, p.arcs)::w) a : ℝ) =
        (k : ℝ) * (p.flow a : ℝ) + (mass w a : ℝ) := by simp [mass, bit_eq]
    constructor
    · intro a
      dsimp
      rw [heq]
      exact add_nonneg (hk.1 a) (hr.1 a)
    · intro v
      rw [funext heq]
      have hh := hk.2 v
      have ht := hr.2 v
      simp only [div, realEndpointBalance, Finset.sum_add_distrib, weight, List.map_cons,
        List.sum_cons, Nat.cast_add] at hh ht ⊢
      split_ifs at hh ht ⊢ <;> linarith

theorem Table.scaled_flow (h : Table tail head s t tab) {i : Fin 3} {w : Mixture A}
    (hw : ∀ z ∈ w, z.2 ∈ tab (t i)) (D : ℕ) :
    RealSTFlow tail head s (t i) ((weight w : ℝ) / D) (scaled D w) := by
  have hh := (h.mass_flow (i := i) hw).scale tail head (show 0 ≤ (D : ℝ)⁻¹ by positivity)
  unfold scaled
  simpa only [div_eq_mul_inv, mul_comm] using hh

variable {w : Fin 3 → Mixture A} {D : ℕ} {r : Rules A}

def blue (w : Fin 3 → Mixture A) (a : A) : ℤ := mass (w 0) a + mass (w 1) a

def total (w : Fin 3 → Mixture A) (a : A) : ℤ := blue w a + mass (w 2) a

noncomputable def point (D : ℕ) (w : Fin 3 → Mixture A) := fun i => scaled D (w i)

omit [Fintype A] [DecidableEq V] in
theorem point_blue (D : ℕ) (w : Fin 3 → Mixture A) (a : A) :
    point D w 0 a + point D w 1 a = (blue w a : ℝ) / D := by
  simp [point, scaled, blue, add_div]

omit [Fintype A] [DecidableEq V] in
theorem point_total (D : ℕ) (w : Fin 3 → Mixture A) (a : A) :
    point D w 0 a + point D w 1 a + point D w 2 a = (total w a : ℝ) / D := by
  rw [point_blue]
  simp [point, scaled, total, add_div]

/-- Integer checks on the specific weighted lists. -/
structure Witness (tab : V → List (List A)) (t : Fin 3 → V) (r : Rules A)
    (D : ℕ) (w : Fin 3 → Mixture A) : Prop where
  positive : 0 < D
  listed : ∀ i, ∀ z ∈ w i, 0 < z.1 ∧ z.2 ∈ tab (t i)
  weights : ∀ i, weight (w i) = D
  lower : ∀ a, r.lower a * (D : ℤ) ≤ total w a
  mid : ∀ a ∈ r.mid, blue w a ≤ (D : ℤ)
  thin : ∀ a ∈ r.thin, total w a ≤ (D : ℤ)
  support : ∀ a, 0 < total w a

theorem Witness.feasible (hw : Witness tab t r D w) (h : Table tail head s t tab) :
    Feasible tail head s t r.T r.M r.lower (point D w) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hw.positive
  constructor
  · intro i
    have hf := h.scaled_flow (i := i) (w := w i) (fun z hz => (hw.listed i z hz).2) D
    rw [hw.weights, div_self hd.ne'] at hf
    exact hf
  · intro a
    rw [point_total, le_div_iff₀ hd]
    exact_mod_cast hw.lower a
  · intro a ha
    rw [point_total, div_le_iff₀ hd, one_mul]
    exact_mod_cast hw.thin a ha
  · intro a ha
    rw [point_blue, div_le_iff₀ hd, one_mul]
    exact_mod_cast hw.mid a ha

omit [Fintype A] [DecidableEq V] in
theorem Witness.positive_total (hw : Witness tab t r D w) (a : A) :
    0 < point D w 0 a + point D w 1 a + point D w 2 a := by
  rw [point_total]
  exact div_pos (by exact_mod_cast hw.support a) (by exact_mod_cast hw.positive)

end Msverify.K3.Q2.Crossing
