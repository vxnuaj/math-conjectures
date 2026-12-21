module
public import PlanarCover.Walk
@[expose] public section
namespace Cover
open Finset
variable {V : Type} [DecidableEq V] (N : V → Finset V)

/-- Probability that some target is unvisited after t transitions. -/
def late : ℕ → Finset V → V → ℚ
  | 0, S, x => if (S.erase x).Nonempty then 1 else 0
  | t+1, S, x => avg N x (late t (S.erase x))

omit [DecidableEq V] in
lemma avg_sum (x : V) (hp : (N x).Nonempty) (S : Finset V)
    (a : ℚ) (c : V → ℚ) (f : V → V → ℚ) :
    avg N x (fun y => a + ∑ v ∈ S, c v * f v y) =
    a + ∑ v ∈ S, c v * avg N x (f v) := by
  have hd : ((N x).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  unfold avg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s := N x)]
  simp only [← mul_sum,div_eq_mul_inv]
  rw [add_mul,mul_assoc, mul_comm a,← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  simp only [sum_mul,mul_assoc]

variable (s q : V → ℚ) (pos : ∀ x, (N x).Nonempty)
    (hs : ∀ v, 0 < s v) (hq : ∀ v, 0 ≤ q v)
    (rate : ∀ v t x, (1-q v)*(s v + hit N v t x) ≤ 1)

include pos hs hq rate in
lemma decay (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (t r : ℕ) (S : Finset V) (x : V) :
    avg N x (fun y => ∑ v ∈ S.erase x, (w v*q v^r)*(s v + hit N v t y)) ≤
    ∑ v ∈ S, (w v*q v^(r+1))*(s v + hit N v (t+1) x) := by
  have aux := avg_sum N x (pos x) (S.erase x) 0 (fun v => w v*q v^r)
    (fun v y => s v + hit N v t y)
  simp only [zero_add] at aux
  rw [aux]
  refine le_trans (b := ∑ v ∈ S.erase x, (w v*q v^(r+1))*(s v + hit N v (t+1) x))
    (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_)
  · rw [avg_shift N x (pos x),pow_succ,← mul_assoc,mul_assoc (w v * q v ^ r)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw v) (pow_nonneg (hq v) _))
    have h := rate v (t+1) x
    rw [hit,if_neg (mem_erase.mp hv).1.symm] at h ⊢
    linarith
  · exact fun v _ _ => mul_nonneg (mul_nonneg (hw v) (pow_nonneg (hq v) _))
      (add_nonneg (hs v).le (hit_nn N v _ x))

include pos hs hq rate in
theorem late_bound (t : ℕ) (S : Finset V) (x : V) :
    late N t S x ≤ ∑ v ∈ S, ((s v)⁻¹*q v^t)*(s v + hit N v t x) := by
  induction t generalizing x S with
  | zero =>
    simp only [late,hit,pow_zero,mul_one,add_zero,inv_mul_cancel₀ (hs _).ne']
    split
    next h =>
      obtain ⟨v,hv⟩ := h
      exact single_le_sum (f := fun _ => (1:ℚ)) (fun _ _ => zero_le_one) (mem_erase.mp hv).2
    next => exact sum_nonneg fun _ _ => zero_le_one
  | succ t ih =>
    rw [late]
    exact (avg_mono N x (ih _)).trans
      (decay N s q pos hs hq rate (fun v => (s v)⁻¹)
        (fun v => inv_nonneg.mpr (hs v).le) t t S x)

include pos hs hq rate in
theorem target_cost (t r : ℕ) (S : Finset V) (x : V) :
    cost N t S x ≤ r + ∑ v ∈ S, q v^r*(s v + hit N v t x) := by
  induction t generalizing x S r with
  | zero =>
    exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun v _ =>
      mul_nonneg (pow_nonneg (hq v) _) (add_nonneg (hs v).le (hit_nn N v _ x)))
  | succ t ih =>
    rw [cost]
    split
    next hn =>
      have step (i : ℕ) := avg_mono N x (ih i (S.erase x))
      cases r with
      | zero =>
        have h := step 0
        rw [Nat.cast_zero,avg_sum N x (pos x) (S.erase x) 0 (fun v => q v^0)
          (fun v y => s v + hit N v t y)] at h
        let f := fun v => s v + hit N v (t+1) x
        have e : ∀ v ∈ S.erase x, avg N x (fun y => s v + hit N v t y) = f v - 1 := by
          intro v hv
          unfold f
          rw [avg_shift N x (pos x),hit,if_neg (mem_erase.mp hv).1.symm]
          ring
        simp only [Nat.cast_zero, zero_add,pow_zero,one_mul] at h ⊢
        rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
        have hc : (1:ℚ) ≤ (S.erase x).card := by exact_mod_cast card_pos.mpr hn
        have he : ∑ v ∈ S.erase x, f v ≤ ∑ v ∈ S, f v :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun v _ _ => add_nonneg (hs v).le (hit_nn N v _ x)
        change _ ≤ ∑ v ∈ S, f v
        linarith
      | succ i =>
        have h := step i
        have e := decay N s q pos hs hq rate (fun _ => 1) (fun _ => zero_le_one) t i S x
        simp only [one_mul] at e
        have a := avg_formula N x (pos x) (S.erase x) i 1
          (fun v y => q v^i*(s v + hit N v t y))
        have z := avg_formula N x (pos x) (S.erase x) 0 1
          (fun v y => q v^i*(s v + hit N v t y))
        simp only [one_mul,zero_add] at a z
        rw [a,← z] at h
        rw [Nat.cast_succ]
        linarith
    next => exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun v _ =>
      mul_nonneg (pow_nonneg (hq v) _) (add_nonneg (hs v).le (hit_nn N v _ x)))
end Cover
