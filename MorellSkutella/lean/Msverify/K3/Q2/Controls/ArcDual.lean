/-
Weak duality for a specified value of one red arc. The graph below
consists only of enabled arcs. A deleted potential arc has no variable.
The thin capacity is explicit and may be rational.
-/
import Msverify.K3.Q2.Dual
import Msverify.K3.Q2.Controls.Checks

namespace Msverify.K3.Q2.Controls.ArcDual

open Crossing JointFractional

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

def blueSupply (s : V) (t : Fin 3 → V) (v : V) : ℤ :=
  endpointBalance s (t 0) 1 v + endpointBalance s (t 1) 1 v

def redSupply (s : V) (t : Fin 3 → V) (v : V) : ℤ := endpointBalance s (t 2) 1 v

structure Pair (tail head : A → V) (s : V) (t : Fin 3 → V) (R : Rules A)
    (c : ℚ) (g r : A → ℝ) : Prop where
  blue : ∀ a, 0 ≤ g a
  red : ∀ a, 0 ≤ r a
  blueDiv : ∀ v, div tail head g v = (blueSupply s t v : ℝ)
  redDiv : ∀ v, div tail head r v = (redSupply s t v : ℝ)
  lower : ∀ a, (R.lower a : ℝ) ≤ g a + r a
  thin : ∀ a ∈ R.thin, g a + r a ≤ (c : ℝ)
  mid : ∀ a ∈ R.mid, g a ≤ 1

variable {tail head : A → V} {s : V} {t : Fin 3 → V} {R : Rules A}
  {c : ℚ} {g r : A → ℝ} {d : A}

omit [Fintype V] [DecidableEq A] in
theorem combine {y : Fin 3 → A → ℝ}
    (h : Feasible tail head s t R.T R.M R.lower y) :
    Pair tail head s t R 1 (fun a => y 0 a + y 1 a) (y 2) := by
  refine ⟨fun a => add_nonneg ((h.unit 0).1 a) ((h.unit 1).1 a), (h.unit 2).1, ?_, ?_,
    h.lower, fun a ha => ?_, h.mid⟩
  · intro v
    have he : div tail head (fun a => y 0 a + y 1 a) v =
        div tail head (y 0) v + div tail head (y 1) v := by
      simp only [div, Finset.sum_add_distrib]
      ring
    rw [he, (h.unit 0).2, (h.unit 1).2, blueSupply, Int.cast_add,
      endpointBalance_one_cast, endpointBalance_one_cast]
  · intro v
    rw [(h.unit 2).2, redSupply, endpointBalance_one_cast]
  · rw [Rat.cast_one]
    exact h.thin a ha

structure Cert (V A : Type*) where
  φ : V → ℚ
  ψ : V → ℚ
  μ : A → ℚ
  τ : A → ℚ
  β : A → ℚ
  κ : ℚ

namespace Cert

variable (C : Cert V A)

def offset (s : V) (t : Fin 3 → V) (R : Rules A) (c : ℚ) : ℚ :=
  (∑ v, C.φ v * (blueSupply s t v : ℚ)) + (∑ v, C.ψ v * (redSupply s t v : ℚ)) +
    (∑ a, (c * C.τ a + C.β a - C.μ a * R.lower a))

structure Valid (tail head : A → V) (R : Rules A) (d : A) : Prop where
  lower : ∀ a, 0 ≤ C.μ a
  thin : ∀ a, 0 ≤ C.τ a ∧ (a ∉ R.thin → C.τ a = 0)
  mid : ∀ a, 0 ≤ C.β a ∧ (a ∉ R.mid → C.β a = 0)
  blue : ∀ a, 0 ≤ C.φ (tail a) - C.φ (head a) - C.μ a + C.τ a + C.β a
  red : ∀ a, 0 ≤ C.ψ (tail a) - C.ψ (head a) - C.μ a + C.τ a +
    (if a = d then C.κ else 0)

variable {C}

private theorem inequality {x y j cap u v m e k : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : j ≤ x + y)
    (hm : 0 ≤ m) (ht : 0 ≤ e * (cap - (x+y))) (hb : 0 ≤ k * (1-x))
    (hu : 0 ≤ u - m + e + k) (hv : 0 ≤ v - m + e) :
    0 ≤ x*u + y*v + (cap*e + k - m*j) := by
  linarith only [mul_nonneg hm (sub_nonneg.mpr hl), ht, hb, mul_nonneg hx hu, mul_nonneg hy hv]

/-- No integrality or dual attainment theorem is needed for this implication. -/
theorem Valid.weak (h : C.Valid tail head R d) (p : Pair tail head s t R c g r) :
    0 ≤ (C.offset s t R c : ℝ) + (C.κ : ℝ) * r d := by
  have he : (C.κ : ℝ) * r d =
      ∑ a, r a * (if a = d then (C.κ : ℝ) else 0) := by simp [mul_ite, mul_comm]
  rw [he,offset]
  push_cast
  simp_rw [← p.blueDiv, ← p.redDiv]
  rw [Dual.div_pairing, Dual.div_pairing, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro a _
  let z := if a = d then (C.κ : ℝ) else 0
  have hτ : 0 ≤ (C.τ a : ℝ) * ((c : ℝ) - (g a + r a)) := by
    by_cases ha : a ∈ R.thin
    · exact mul_nonneg (by exact_mod_cast (h.thin a).1) (sub_nonneg.mpr (p.thin a ha))
    · simp [(h.thin a).2 ha]
  have hβ : 0 ≤ (C.β a : ℝ) * (1 - g a) := by
    by_cases ha : a ∈ R.mid
    · exact mul_nonneg (by exact_mod_cast (h.mid a).1) (sub_nonneg.mpr (p.mid a ha))
    · simp [(h.mid a).2 ha]
  have hφ : 0 ≤ (C.φ (tail a) : ℝ) - C.φ (head a) - C.μ a + C.τ a + C.β a := by
    exact_mod_cast h.blue a
  have hψ : 0 ≤ ((C.ψ (tail a) : ℝ) - C.ψ (head a) + z) - C.μ a + C.τ a := by
    have hh : 0 ≤ (C.ψ (tail a) : ℝ) - C.ψ (head a) - C.μ a + C.τ a + z := by
      unfold z
      have ha := h.red a
      split_ifs at ha ⊢ <;> exact_mod_cast ha
    linarith
  have hh := inequality (p.blue a) (p.red a) (p.lower a)
    (show 0 ≤ (C.μ a : ℝ) by exact_mod_cast h.lower a) hτ hβ hφ hψ
  unfold z at hh
  linarith only [hh]

theorem Valid.excludes (h : C.Valid tail head R d)
    (p : Pair tail head s t R c g r) (q : ℚ) (hneg : C.offset s t R c + C.κ * q < 0) :
    r d ≠ (q : ℝ) := by
  intro he
  have hh := h.weak p
  rw [he] at hh
  exact hneg.not_ge (by exact_mod_cast hh)

end Cert

/-- Two rational certificates with these normalizations pin the
designated real red coordinate to exactly one half. -/
structure Half (tail head : A → V) (s : V) (t : Fin 3 → V) (R : Rules A) (c : ℚ) (d : A)
    (F G : Cert V A) : Prop where
  plus : F.Valid tail head R d
  minus : G.Valid tail head R d
  lower : F.offset s t R c = -1 ∧ F.κ = 2
  upper : G.offset s t R c = 1 ∧ G.κ = -2

variable {F G : Cert V A}

theorem Half.forced (h : Half tail head s t R c d F G) (p : Pair tail head s t R c g r) :
    r d = 1/2 := by
  have hu := h.plus.weak p
  have hv := h.minus.weak p
  rw [h.lower.1,h.lower.2] at hu
  rw [h.upper.1,h.upper.2] at hv
  norm_num at hu hv
  linarith

theorem Half.no_integer (h : Half tail head s t R c d F G) (p : Pair tail head s t R c g r)
    (N : A → ℤ) : r ≠ fun a => (N a : ℝ) := by
  intro hr
  have he := h.forced p
  rw [hr] at he
  have hx : (2 : ℝ) * (N d : ℝ) = 1 := by linarith
  have hi : 2 * N d = 1 := by exact_mod_cast hx
  omega

theorem Half.no_paths (h : Half tail head s t R 1 d F G) :
    ¬ ∃ p, PathFeasible tail head s t R.T R.M R.lower p := by
  rintro ⟨p,hp⟩
  exact h.no_integer (combine hp.toFeasible) (p 2).flow rfl

end Msverify.K3.Q2.Controls.ArcDual
