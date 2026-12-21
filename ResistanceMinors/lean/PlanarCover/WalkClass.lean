module
public import PlanarCover.OneSum
public import PlanarCover.MinorCover
public import PlanarCover.HeapReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! The every-start cover bound on minor-closed families closed under
one-vertex sums, and the converse even with a cap-dependent threshold. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Heap Real

def uniformWalk (F : Family) :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : V → Finset V), F.mem G → SimpleConnected G → 1 < Fintype.card V →
    n₀ ≤ Fintype.card V → ∀ D : ℕ, (∀ v, (G v).card ≤ D) →
    ∀ x, Summable (Law.tailProb G x) ∧ c * price (Fintype.card V) D ≤ Law.expected G x

def eventualWalk (F : Family) :=
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 3 ≤ D → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : V → Finset V), F.mem G → SimpleConnected G → 1 < Fintype.card V →
    n₀ ≤ Fintype.card V → (∀ v, (G v).card ≤ D) →
    ∃ x, c * price (Fintype.card V) D ≤ Law.expected G x

variable {F : Family}

theorem uniform_of_forbidden (h : forbidden F) : uniformWalk F := by
  obtain ⟨k,hk,g⟩ := h
  have u : 0 < optimum k := by linarith only [lower_optimum hk]
  refine ⟨1/(32*optimum k),by positivity,⌈exp 96⌉₊,?_⟩
  intro V _ _ G m sc n v D cap x
  have np : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have a : 96 ≤ log (Fintype.card V) := (le_log_iff_exp_le np).mpr (Nat.ceil_le.mp v)
  have q := Law.minor_lower sc n cap hk (g G m) x a
  refine ⟨q.1,le_trans (le_of_eq ?_) q.2⟩
  unfold price
  rw [div_mul_div_comm,one_mul]

theorem eventual_of_uniform (h : uniformWalk F) : eventualWalk F := by
  obtain ⟨c,p,m,w⟩ := h
  refine ⟨c,p,fun D _ => ⟨m,?_⟩⟩
  intro V _ _ G i s n z a
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨x,(w G i s n z D a x).2⟩

theorem forbidden_of_eventual (cl : Closed F) (join : JoinClosed F)
    (h : eventualWalk F) : forbidden F := by
  by_contra all
  obtain ⟨c,p,r⟩ := h
  obtain ⟨D,hd,w⟩ := heap_witness p
  obtain ⟨n₀,g⟩ := r D hd
  obtain ⟨b,k,z,n,sc,cap,f⟩ := w n₀
  obtain ⟨x,l⟩ := g _ (heap_mem cl join all b k) sc n z cap
  exact (f x).2.not_ge l

theorem walk_classification (F : Family) (cl : Closed F) (join : JoinClosed F) :
    (uniformWalk F ↔ forbidden F) ∧ (eventualWalk F ↔ forbidden F) :=
  ⟨⟨fun h => forbidden_of_eventual cl join (eventual_of_uniform h), uniform_of_forbidden⟩,
    ⟨forbidden_of_eventual cl join,fun h => eventual_of_uniform (uniform_of_forbidden h)⟩⟩

end Cover.Voltage
end
