module
public import PlanarCover.WalkClass
/-! Absorbing the bounded orders and the one-point graph in the
family version of the covering criterion. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Finset Real

def allWalk (F : Family) :=
  ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : V → Finset V), F.mem G → SimpleConnected G →
    ∀ D : ℕ, (∀ v, (G v).card ≤ D) →
    ∀ x, Summable (Law.tailProb G x) ∧ c * price (Fintype.card V) D ≤ Law.expected G x

lemma expected_one {V : Type} [Fintype V] [DecidableEq V]
    {G : V → Finset V} (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V) :
    1 ≤ Law.expected G x := by
  have s : Summable (Law.tailProb G x) := Law.sums sc n _ x
  have f (i) : 0 ≤ Law.tailProb G x i := by
    unfold Law.tailProb
    exact_mod_cast Law.survival_nonneg G univ x i
  have e : (univ.erase x).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ x),card_univ]
    omega
  have z : Law.tailProb G x 0 = 1 := by simp [Law.tailProb,Law.survival_eq,late,e]
  exact z.symm.trans_le (s.le_tsum 0 fun i _ => f i)

theorem all_of_uniform {F : Family} (h : uniformWalk F) : allWalk F := by
  obtain ⟨c,hc,m,t⟩ := h
  let K : ℝ := (m:ℝ)+1
  have hp : 0 < K := by unfold K;positivity
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨min c (log 2/K^3),by positivity,?_⟩
  intro V _ _ G j sc D cap x
  by_cases n : 1 < Fintype.card V
  · have p := price_pos D n
    refine ⟨Law.sums sc n _ x,?_⟩
    by_cases z : m ≤ Fintype.card V
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p.le).trans (t G j sc n z D cap x).2
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) p.le)
      (le_trans ?_ (expected_one sc n x))
    have w : (Fintype.card V:ℝ) ≤ K := by
      unfold K
      exact_mod_cast (show Fintype.card V ≤ m+1 by omega)
    have a : (1:ℝ) < Fintype.card V := by exact_mod_cast n
    have ma : log (Fintype.card V) ≤ K :=
      le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
    have q : log 2 ≤ log ((D:ℝ)+2) := log_le_log (by norm_num) (by simp)
    have e : (Fintype.card V:ℝ)*(log (Fintype.card V))^2 ≤ K^3 := by
      rw [show K^3 = K*K^2 by ring]
      gcongr
    rw [price,div_mul_div_comm,div_le_iff₀ (mul_pos (pow_pos hp 3) (l.trans_le q)),one_mul,mul_comm (K^3)]
    exact mul_le_mul q e (by positivity) (l.trans_le q).le
  have one : Fintype.card V = 1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
    omega
  have i := Fintype.card_le_one_iff_subsingleton.mp one.le
  have z : Law.tailProb G x = 0 := by
    funext t
    have u (w : Fin t → V) : ¬ Law.misses univ x w := by
      simp [Law.misses,Subsingleton.elim _ x]
    simp [Law.tailProb,Law.survival,u]
  simp [Law.expected,z,one,price]
  exact summable_zero

theorem all_walk_classification (F : Family) (cl : Closed F) (join : JoinClosed F) :
    allWalk F ↔ forbidden F := by
  refine ⟨?_,fun h => all_of_uniform (uniform_of_forbidden h)⟩
  rintro ⟨c,p,u⟩
  exact (walk_classification F cl join).1.mp
    ⟨c,p,0,fun G j sc _ _ => u G j sc⟩
end Cover.Voltage
end
