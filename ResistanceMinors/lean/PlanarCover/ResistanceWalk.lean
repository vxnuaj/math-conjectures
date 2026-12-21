module
public import PlanarCover.AllWalk
public import PlanarCover.ResistanceHitting
/-! The actual maximum degree and a start attaining the maximum
expected time. The constant precedes the degree cap and threshold. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Real Finset Law

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {D k : ℕ}

def maxDeg (G : V → Finset V) := univ.sup fun x => (G x).card

omit [DecidableEq V] in
lemma maxDeg_spec (G : V → Finset V) (D : ℕ) :
    maxDeg G ≤ D ↔ ∀ x, (G x).card ≤ D := by simp [maxDeg]

omit [DecidableEq V] in
lemma maxDeg_bound (G : V → Finset V) (x : V) : (G x).card ≤ maxDeg G :=
  (maxDeg_spec G _).mp le_rfl x

lemma price_mono {d D : ℕ} (h : d ≤ D) (n : ℕ) : price n D ≤ price n d := by
  unfold price
  exact div_le_div_of_nonneg_left (by positivity) (cap_log _) (log_le_log (by positivity)
    (add_le_add_left (by exact_mod_cast h) _))

theorem cover_bound (sc : SimpleConnected G) (n : 1 < Fintype.card V) (hk : 0 < k)
    (ex : Excludes G (k+1)) (z : V) :
    let N := (Fintype.card V:ℝ)
    let L := log N
    let d := log ((maxDeg G:ℝ)+2)
    Summable (tailProb G z) ∧
      (N-1)*L*(L-4*log (1+L)-8)/(8*optimum k*d) ≤ expected G z ∧
      (96 ≤ L → N*L^2/(32*optimum k*d) ≤ (N-1)*L*(L-4*log (1+L)-8)/(8*optimum k*d)) := by
  refine ⟨sums sc n _ z,minor_time sc n (maxDeg_bound _) hk ex z,?_⟩
  intro large
  have p : 0 < optimum k := by linarith only [lower_optimum hk]
  have w := cap_log (maxDeg G)
  have b : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 2 ≤ Fintype.card V from n)
  have l := log_natCast_nonneg (Fintype.card V)
  have a := mul_le_mul (by linarith only [b] : (Fintype.card V:ℝ)/2 ≤ Fintype.card V - 1)
    (packGain_large large) (by positivity) (by linarith only [b])
  unfold packGain at a
  field_simp
  linarith only [a]

def actualWalk (F : Family) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
    F.mem G → SimpleConnected G → ∀ x,
      Summable (tailProb G x) ∧ c * price (Fintype.card V) (maxDeg G) ≤ expected G x

def capWorst (F : Family) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 3 ≤ D → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : V → Finset V), F.mem G → SimpleConnected G → 1 < Fintype.card V →
    n₀ ≤ Fintype.card V → maxDeg G ≤ D →
    ∃ x, (∀ y, expected G y ≤ expected G x) ∧ Summable (tailProb G x) ∧
      c * price (Fintype.card V) D ≤ expected G x

theorem actual_iff (F : Family) : actualWalk F ↔ allWalk F := by
  constructor
  · rintro ⟨c,p,h⟩
    refine ⟨c,p,?_⟩
    intro V _ _ G i sc D a x
    obtain ⟨s,e⟩ := h G i sc x
    exact ⟨s,(mul_le_mul_of_nonneg_left (price_mono ((maxDeg_spec G D).mpr a) _) p.le).trans e⟩
  rintro ⟨c,p,h⟩
  exact ⟨c,p,fun G i sc => h G i sc _ (maxDeg_bound _)⟩

theorem worst_iff (F : Family) : capWorst F ↔ eventualWalk F := by
  constructor
  · rintro ⟨c,p,h⟩
    refine ⟨c,p,fun D z => ?_⟩
    obtain ⟨n₀,u⟩ := h D z
    refine ⟨n₀,?_⟩
    intro V _ _ G i sc n l t
    obtain ⟨x,_,_,m⟩ := u G i sc n l ((maxDeg_spec G D).mpr t)
    exact ⟨x,m⟩
  rintro ⟨c,p,h⟩
  refine ⟨c,p,fun D z => ?_⟩
  obtain ⟨n₀,u⟩ := h D z
  refine ⟨n₀,?_⟩
  intro V _ _ G i sc n l t
  obtain ⟨y,g⟩ := u G i sc n l ((maxDeg_spec G D).mp t)
  obtain ⟨x,_,b⟩ := exists_max_image univ (expected G) ⟨y,mem_univ _⟩
  exact ⟨x,fun v => b v (mem_univ _),sums sc n _ _,g.trans (b y (mem_univ _))⟩

theorem walk_criteria (F : Family) (cl : Closed F) (join : JoinClosed F) :
    (actualWalk F ↔ forbidden F) ∧ (capWorst F ↔ forbidden F) :=
  ⟨(actual_iff F).trans (all_walk_classification F cl join),
    (worst_iff F).trans (walk_classification F cl join).2⟩

end Cover.Voltage
end
