import Covering.Weight

/-! The best trace has asymptotic constant two. The unrestricted
ternary problem is distinct from minimization over traces. -/
open Finset Real Filter Topology
noncomputable section
namespace Polar.Ternary
variable {d : ℕ} {A : Finset (V d)}

lemma split_weight (s : Finset (Fin d)) :
    (2:ℝ)^s.card + 2^(d-s.card) ≤
      (max (2^s.card) (2^(d-s.card)) : ℕ) + (√2)^d := by
  have hh : (2:ℝ)^s.card * 2^(d-s.card) = (√2 ^ d)^2 := by
    have hs : s.card ≤ d := by simpa using card_le_univ s
    rw [← pow_add,Nat.add_sub_of_le hs,← pow_mul,mul_comm d 2,pow_mul,sq_sqrt (by norm_num)]
  push_cast
  have h0 : 0 ≤ √2 ^ d := by positivity
  rcases le_total ((2:ℝ)^s.card) (2^(d-s.card)) with h|h
  · rw [max_eq_right h,add_comm]
    apply add_le_add_right
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^s.card by positivity)]
  rw [max_eq_left h]
  apply add_le_add_right
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^(d-s.card) by positivity)]

def norm (A : Finset (V d)) : ℝ := 2^d * (trace A).card / 3^d
def loss : ℝ := 2*√2/3

theorem barrier (ha : Flat A) : 2-loss^d ≤ norm A := by
  have he := sum_le_sum (s := (univ : Finset (Fin d)).powerset) fun s _ => split_weight s
  rw [sum_add_distrib,sum_add_distrib,weight0,weight1,sum_const,nsmul_eq_mul,
    card_powerset,card_univ,Fintype.card_fin] at he
  have hc := Nat.cast_le (α := ℝ) |>.mpr (trace_lower ha)
  rw [Nat.cast_sum] at hc
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_pow] at he
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [norm,loss,div_pow,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem good (d : ℕ) : ∃ A : Finset (V d), Flat A ∧ norm A ≤ 2 := by
  obtain ⟨S,hs,hc,_⟩ := exact_one d
  obtain ⟨A,ha,he,h⟩ := average (univ : Finset (Word d)) embed (fun _ _ => singular _) hs
  rw [hc] at he
  rw [words,hc] at h
  change (points d).card * (trace A).card ≤ 3^d*2^d at h
  have h1 := Nat.mul_le_mul_left 2 h
  rw [← mul_assoc,size,mul_comm (3^d),mul_left_comm 2, mul_assoc] at h1
  have h2 := Nat.le_of_mul_le_mul_left h1 (show 0 < 2^d by positivity)
  have h3 : 2^d*(trace A).card ≤ 2*3^d :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h2
  exact ⟨A,extremal.mp ⟨ha,he.le⟩,(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h3)⟩

def best (d : ℕ) :=
  minimum fun S : Finset (Word d) => ∃ A : Finset (V d), Flat A ∧ S = trace A

theorem barrier_limit :
    Tendsto (fun d : ℕ => (2:ℝ)^d * best d / 3^d) atTop (𝓝 2) := by
  have hlo : 0 ≤ loss := by unfold loss; positivity
  have hhi : loss < 1 := by
    rw [loss,div_lt_iff₀ (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := (tendsto_const_nhds (x := (2:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hlo hhi)
  rw [sub_zero] at h
  have each (d : ℕ) : 2-loss^d ≤ (2:ℝ)^d*best d/3^d ∧ (2:ℝ)^d*best d/3^d ≤ 2 := by
    obtain ⟨A,ha,hc⟩ := good d
    obtain ⟨⟨S,⟨B,hb,rfl⟩,he⟩,hm⟩ := optimal
      (H := fun S => ∃ A : Finset (V d), Flat A ∧ S = trace A)
      (S := trace A) ⟨A,ha,rfl⟩
    change (trace B).card = best d at he
    change best d ≤ (trace A).card at hm
    refine ⟨by rw [← he]; exact barrier hb,le_trans ?_ hc⟩
    unfold norm
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun d => (each d).1) (fun d => (each d).2)

end Polar.Ternary
