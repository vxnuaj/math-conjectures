/-
A lower count of three forces every unit onto an arc. A second such
arc may force all three labels across an intermediate connector. The
argument applies to real unit flows as well as paths.
-/
import Msverify.K3.Q2.Controls.Checks

namespace Msverify.K3.Q2.Controls

open JointFractional Crossing Selectors Foundation

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A} {tail head : A → V} {I : K3Instance tail head}

theorem force (h : G.Sound) (a : A) (ha : G.rules.lower a = 3)
    {y : Fin 3 → A → ℝ}
    (hu : ∀ i, RealSTFlow G.tail G.head G.s (G.t i) 1 (y i))
    (hl : ∀ e, (G.rules.lower e : ℝ) ≤ y 0 e + y 1 e + y 2 e) :
    ∀ i, y i a = 1 := by
  have hh (i : Fin 3) : y i a ≤ 1 :=
    ((hu i).pathDecomposition _ _ h.dag (h.ne i) zero_le_one).flow_le_value _ _ a
  have h3 := hl a
  rw [ha] at h3
  push_cast at h3
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hh 0, hh 1, hh 2]

def Connector (G : Sample V A) (a b c : A) : Prop :=
  G.rules.lower a = 3 ∧ G.rules.lower b = 3 ∧
    ∀ i, ∀ l ∈ G.tab (G.t i), bit l a + bit l b ≤ 1 + bit l c

theorem Connector.all {a b c : A} (hc : Connector G a b c) (h : G.Sound)
    {y : Fin 3 → A → ℝ}
    (hu : ∀ i, RealSTFlow G.tail G.head G.s (G.t i) 1 (y i))
    (hl : ∀ e, (G.rules.lower e : ℝ) ≤ y 0 e + y 1 e + y 2 e) :
    ∀ i, y i c = 1 := by
  intro i
  have ha := force h _ hc.1 hu hl i
  have hb := force h _ hc.2.1 hu hl i
  have dec := (hu i).pathDecomposition _ _ h.dag (h.ne i) zero_le_one
  have h1 := dec.flow_le_value _ _ c
  have hle : y i a + y i b ≤ 1 + y i c := by
    obtain ⟨w, hw, hw1, hy⟩ := dec
    rw [hy, hy, hy, ← hw1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hp := hc.2.2 i p.arcs (h.table.complete p)
    simp only [bit_eq] at hp
    have hp' : (p.flow a : ℝ) + p.flow b ≤ 1 + (p.flow c : ℝ) := by exact_mod_cast hp
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hp' (hw p)
  linarith

/-- Experimental BOX-G discards both the thin and mid caps. -/
def BoxG (X : K3FractionalFlow tail head I) (N : A → ℤ) :=
  (∀ a, X.undiscountedLower a ≤ N a ∧ N a ≤ ⌈X.roundedAggregate a / I.c⌉) ∧
  ∀ v, div tail head N v = absorbedSupply tail head I v

theorem Connector.integral {a b c : A} (hc : Connector G a b c) (h : G.Sound)
    {N : A → ℤ} (hn : ∀ e, 0 ≤ N e)
    (hd : ∀ v, div G.tail G.head N v = absorbedSupply G.tail G.head h.K v)
    (hl : ∀ e, G.rules.lower e ≤ N e) :
    N c = 3 := by
  obtain ⟨p, he⟩ := three_paths h.dag h.ne hn
    (fun v => (hd v).trans (absorbed_eq_all h.q_one v))
  let y := fun i e => ((p i).flow e : ℝ)
  have hu (i) : RealSTFlow G.tail G.head G.s (G.t i) 1 (y i) :=
    ⟨fun e => by dsimp [y]; exact_mod_cast (p i).flow_nonneg e, (p i).real_div_flow⟩
  have hl' (e) : (G.rules.lower e : ℝ) ≤ y 0 e + y 1 e + y 2 e := by
    have ht := hl e
    rw [← he] at ht
    dsimp [y]
    exact_mod_cast ht
  have hc' (i) : (p i).flow c = 1 := by
    have hi := hc.all h hu hl' i
    dsimp [y] at hi
    exact_mod_cast hi
  rw [← he, pathLoad, hc', hc', hc']
  decide

theorem Connector.no_box {a b c : A} (hc : Connector G a b c) (h : G.Sound)
    (hz : G.normalized c = 2 * G.D) : ¬ ∃ N, BoxG h.X N := by
  rintro ⟨N, hl, hd⟩
  have hn (e : A) : 0 ≤ G.rules.lower e := by
    rw [← h.lower_eq, K3FractionalFlow.undiscountedLower]
    exact Int.ceil_nonneg (div_nonneg (le_max_left _ _) h.K.e2_pos.le)
  have hl' (e : A) : G.rules.lower e ≤ N e := by rw [← h.lower_eq]; exact (hl e).1
  have he := hc.integral h (fun e => (hn e).trans (hl' e)) hd hl'
  have hup := (hl c).2
  have hc0 : h.K.c = (G.d 2 : ℝ) := h.e2_eq
  have hx : h.X.roundedAggregate c / h.K.c = 2 := by
    rw [h.rounded_eq, hz, hc0]
    push_cast
    field_simp [h.Dpos.ne', (h.demands 2).ne']
  rw [he, hx] at hup
  norm_num at hup

theorem Connector.no_supported_red {a b c : A} (hc : Connector G a b c) (h : G.Sound)
    (hz : G.u 2 c = 0) :
    ¬ ∃ P : DirectedPath G.tail G.head G.s (G.t 2),
      AllCuts h.X P ∧ ∀ e, P.flow e = 1 → 0 < h.X.commodity 2 e := by
  rintro ⟨P, hr, hs⟩
  obtain ⟨ν, hν⟩ := (residual_exists_iff_all_finite_relief _ (h.X.pathDecomposition _ _) P).mpr hr
  obtain ⟨p, hp, _, hg⟩ := (h.carrier_iff _ P).mp (residual_to_carrierPath _ _ _ hν)
  have h1 : (p 2).flow c = 1 := by
    exact_mod_cast hc.all h hg.toFeasible.unit hg.toFeasible.lower 2
  rw [hp] at h1
  have hx := hs c h1
  change 0 < (G.d 2 : ℝ) / G.D * G.u 2 c at hx
  simp [hz] at hx

end Msverify.K3.Q2.Controls
