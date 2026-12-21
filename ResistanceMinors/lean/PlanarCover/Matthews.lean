module
public import PlanarCover.Bellman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Matthews' inequality for a target set, including the first-step
term, directly in terms of expectations under the finite word laws. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset Real

def harmonic : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonic n + 1/((n:ℝ)+1)

lemma log_le (n : ℕ) : log ((n:ℝ)+1) ≤ harmonic n := by
  induction n with
  | zero => simp [harmonic]
  | succ n h =>
    rw [harmonic,Nat.cast_succ]
    have p : (0:ℝ) < n + 1 := by positivity
    have q : (0:ℝ) < (n:ℝ) + 1 + 1 := by positivity
    have b := log_le_sub_one_of_pos (div_pos q p)
    rw [log_div q.ne' p.ne'] at b
    have e : ((n:ℝ)+1+1)/((n:ℝ)+1)-1 = 1/((n:ℝ)+1) := by field_simp; ring
    linarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {M : ℝ}

def estimate (G : V → Finset V) (M : ℝ) (S : Finset V) (x : V) :=
  M * (harmonic S.card - 1) + (∑ v ∈ S, H G v x) / S.card

lemma estimate_lap (sc : SimpleConnected G) (M : ℝ) {S : Finset V} (h : S.Nonempty)
    {x : V} (hx : x ∉ S) :
    lap G (estimate G M S) x = (G x).card := by
  have a (v) (hv : v ∈ S) :
      ∑ y ∈ G x, H G v y = ((G x).card : ℝ) * H G v x - (G x).card := by
    have t := off sc (show x ≠ v by rintro rfl; contradiction)
    rw [lap] at t
    linarith
  have p : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr h
  simp only [lap,estimate,sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul]
  rw [sum_comm (s := G x) (t := S),sum_congr rfl a,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum]
  field_simp
  ring

lemma updated {u m w k : ℝ} (p : 0 < k) (h : m*k ≤ u) :
    m*(w+1/(k+1)-1) + u/(k+1) ≤ m*(w-1) + u/k := by
  field_simp
  linarith

lemma estimate_erase (sc : SimpleConnected G) {S : Finset V} {x : V} (hx : x ∈ S)
    (h : (S.erase x).Nonempty) (sep : ∀ v ∈ S, x ≠ v → M ≤ H G v x) :
    estimate G M S x ≤ estimate G M (S.erase x) x := by
  have k : S.card = (S.erase x).card + 1 := (card_erase_add_one hx).symm
  have lo := sum_le_sum (s := S.erase x) fun v hv =>
    sep v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
  rw [sum_const,nsmul_eq_mul,mul_comm] at lo
  unfold estimate
  rw [← sum_erase_add _ _ hx, H_zero sc,add_zero,k,harmonic,Nat.cast_succ]
  exact updated (by exact_mod_cast card_pos.mpr h) lo

theorem matthews_point (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {S : Finset V} (h : S.Nonempty) (sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → M ≤ H G v u)
    (x : V) : estimate G M S x ≤ target G S x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    have bd (z) (hz : z ∈ S) : estimate G M S z ≤ target G S z := by
      by_cases l : (S.erase z).Nonempty
      · rw [target_erase S z]
        apply (estimate_erase sc hz l (sep z hz)).trans
        exact ih _ (erase_ssubset hz) l (fun u hu v hv =>
          sep u (mem_erase.mp hu).2 v (mem_erase.mp hv).2) z
      have eq := not_nonempty_iff_eq_empty.mp l
      have eq' : S = {z} := by rw [← insert_erase hz,eq]; rfl
      subst S
      simp [estimate,harmonic,H_zero sc,single_zero]
    obtain ⟨z,hz⟩ := h
    apply sub_nonneg.mp
    change 0 ≤ (target G S - estimate G M S) x
    apply min_lap sc (v := z) (sub_nonneg.mpr (bd z hz))
    intro u l
    have m : u ∉ S := fun e => l.not_ge (sub_nonneg.mpr (bd u e))
    rw [lap_sub,target_off sc n ⟨_,hz⟩ m,estimate_lap sc M ⟨_,hz⟩ m,sub_self]

theorem matthews (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {S : Finset V} (h : S.Nonempty) (sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → M ≤ H G v u)
    (x : V) : M*(harmonic S.card-1) ≤ expected G x := by
  have m := matthews_point sc n h sep x
  have e : 0 ≤ (∑ v ∈ S, H G v x)/(S.card : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => H_nn sc _ _) (Nat.cast_nonneg _)
  exact ((le_add_of_nonneg_right e).trans m).trans (target_mono sc n (subset_univ _) _)

end Cover.Law
