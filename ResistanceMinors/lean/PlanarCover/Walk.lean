module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

/-! Time is measured in steps. Truncating the stopping times makes every
expectation a finite rational sum. Bounds hold for *every* horizon. -/
@[expose] public section
namespace Cover
open Finset
variable {V : Type} [DecidableEq V] (N : V → Finset V)

def avg (x : V) (f : V → ℚ) : ℚ := (∑ y ∈ N x, f y) / (N x).card

def hit (v : V) : ℕ → V → ℚ
  | 0, _ => 0
  | t+1, x => if x = v then 0 else 1 + avg N x (hit v t)

def cost : ℕ → Finset V → V → ℚ
  | 0, _, _ => 0
  | t+1, S, x => if (S.erase x).Nonempty then
        1 + avg N x (cost t (S.erase x)) else 0

omit [DecidableEq V] in
lemma avg_mono (x : V) {f g : V → ℚ} (h : ∀ y, f y ≤ g y) :
    avg N x f ≤ avg N x g :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (Nat.cast_nonneg _)

lemma hit_mono (v : V) (t : ℕ) (x : V) : hit N v t x ≤ hit N v (t+1) x := by
  induction t generalizing x with
  | zero => simp [hit, avg]; split <;> norm_num
  | succ t ih =>
    simp only [hit]
    split
    · exact le_rfl
    · exact add_le_add le_rfl (avg_mono N x ih)

lemma hit_nn (v : V) (t : ℕ) (x : V) : 0 ≤ hit N v t x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (hit_mono N v t x)

lemma hit_self (v : V) (t : ℕ) : hit N v t v = 0 := by cases t <;> simp [hit]

variable [Fintype V]

def energy (f : V → ℚ) :=
  ∑ x, f x * ((N x).card * f x - ∑ y ∈ N x, f y)

def volume : ℚ := ∑ x, ((N x).card : ℚ)

theorem hit_bound {R : ℚ} (hr : 0 ≤ R)
    (hd : ∀ (f : V → ℚ) x y, (f x - f y)^2 ≤ R * energy N f)
    (v : V) (t : ℕ) (u : V) : hit N v t u ≤ R * volume N := by
  let f := hit N v t
  obtain ⟨z, _, hz⟩ := exists_max_image univ f ⟨v, mem_univ _⟩
  have hn : ∀ x, 0 ≤ f x := hit_nn N v t
  have hl : ∀ x, (N x).card * f x - ∑ y ∈ N x, f y ≤ ((N x).card : ℚ) := by
    intro x
    have h : 0 ≤ ∑ y ∈ N x, f y := sum_nonneg fun y _ => hn y
    by_cases hx : x = v
    · subst x
      unfold f
      rw [hit_self, mul_zero]
      exact (sub_nonpos.mpr h).trans (Nat.cast_nonneg _)
    by_cases he : (N x).card = 0
    · rw [he, Nat.cast_zero, zero_mul]
      exact sub_nonpos.mpr h
    have hm := hit_mono N v t x
    rw [hit, if_neg hx] at hm
    have hp : 0 < ((N x).card : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have ha : f x - 1 ≤ (∑ y ∈ N x, f y) / (N x).card := by
      rw [sub_le_iff_le_add', ← avg]
      exact hm
    linarith [(le_div_iff₀ hp).mp ha]
  have hu : energy N f ≤ f z * volume N := by
    unfold energy volume
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    exact (mul_le_mul_of_nonneg_left (hl x) (hn x)).trans
      (mul_le_mul_of_nonneg_right (hz x (mem_univ _)) (Nat.cast_nonneg _))
  have h0 : f v = 0 := hit_self N v t
  have hd' := (hd f z v).trans (mul_le_mul_of_nonneg_left hu hr)
  rw [h0, sub_zero] at hd'
  refine (hz u (mem_univ _)).trans ?_
  by_cases h : 0 < f z
  · apply le_of_mul_le_mul_left _ h
    linarith
  · exact (le_of_not_gt h).trans (mul_nonneg hr (sum_nonneg fun _ _ => Nat.cast_nonneg _))


variable {M q : ℚ}

omit [DecidableEq V] [Fintype V] in
lemma avg_formula (x : V) (hp : (N x).Nonempty) (S : Finset V)
    (a c : ℚ) (f : V → V → ℚ) :
    avg N x (fun y => a + c * ∑ v ∈ S, f v y) =
    a + c * ∑ v ∈ S, avg N x (f v) := by
  have hd : ((N x).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  unfold avg
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm (s := N x)]
  simp only [div_eq_mul_inv, ← sum_mul]
  field_simp

omit [Fintype V] in
lemma avg_shift (x : V) (hp : (N x).Nonempty) (v : V) (t : ℕ) :
    avg N x (fun y => M + hit N v t y) = M + avg N x (hit N v t) := by
  have hd : ((N x).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  unfold avg
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype V] in
theorem cost_bound (pos : ∀ x, (N x).Nonempty) (hm : 0 ≤ M)
    (h : ∀ v t x, hit N v t x ≤ M)
    (hq : 0 ≤ q) (hq' : (1 - q) * (2*M) = 1) (hq1 : q ≤ 1)
    (t r : ℕ) (S : Finset V) (x : V) :
    cost N t S x ≤ r + q^r * ∑ v ∈ S, (M + hit N v t x) := by
  induction t generalizing r S x with
  | zero =>
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hq _)
      (sum_nonneg fun v _ => add_nonneg hm (hit_nn N v 0 x)))
  | succ t ih =>
    let T := S.erase x
    let F := fun v y => M + hit N v t y
    let B := fun v => M + hit N v (t+1) x
    have hb : ∀ v, 0 ≤ B v := fun v => add_nonneg hm (hit_nn N v _ x)
    have ht : ∑ v ∈ T, B v ≤ ∑ v ∈ S, B v :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun v _ _ => hb v)
    rw [cost]
    split
    next hn =>
      have ha : ∀ v ∈ T, avg N x (F v) = B v - 1 := by
        intro v hv
        have hvx := (mem_erase.mp hv).1.symm
        unfold F B
        rw [avg_shift N x (pos x), hit, if_neg hvx]
        ring
      have step (i : ℕ) :
          avg N x (cost N t T) ≤ (i : ℚ) + q^i * ∑ v ∈ T, avg N x (F v) :=
        (avg_mono N x (ih i T)).trans_eq (avg_formula N x (pos x) T _ _ F)
      change 1 + avg N x (cost N t T) ≤ (r : ℚ) + q^r * ∑ v ∈ S, B v
      cases r with
      | zero =>
        have hf := step 0
        rw [sum_congr rfl ha, sum_sub_distrib, sum_const, nsmul_eq_mul] at hf
        have hc : (1:ℚ) ≤ T.card := by exact_mod_cast card_pos.mpr hn
        simp only [pow_zero, Nat.cast_zero] at hf ⊢
        linarith
      | succ r =>
        have hf : ∑ v ∈ T, avg N x (F v) ≤ q * ∑ v ∈ S, B v := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hq)
          rw [mul_sum]
          refine sum_le_sum fun v hv => ?_
          rw [ha v hv]
          have hb' : B v ≤ 2*M := by unfold B; linarith [h v (t+1) x]
          linarith [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hq1)]
        rw [Nat.cast_succ, pow_succ]
        linarith [step r, mul_le_mul_of_nonneg_left hf (pow_nonneg hq r)]
    next =>
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hq _)
        (sum_nonneg fun v _ => hb v))

lemma half_block (hq : 0 ≤ q) (m : ℕ) :
    q^m * (1 + m * (1-q)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ i ih =>
    have hp : 0 ≤ (1-q)^2 * ((i:ℚ)+1) := mul_nonneg (sq_nonneg _) (by
      exact add_nonneg (Nat.cast_nonneg _) zero_le_one)
    rw [pow_succ, Nat.cast_succ]
    linarith [mul_nonneg (pow_nonneg hq i) hp]

theorem cover (pos : ∀ x, (N x).Nonempty) (m p : ℕ) (hm : 0 < m)
    (h : ∀ v t x, hit N v t x ≤ m)
    (hc : Fintype.card V ≤ 2^p) (t : ℕ) (x : V) :
    cost N t univ x ≤ 2 * (m:ℚ) * (p+1) := by
  let q : ℚ := 1 - 1/(2*m)
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℚ) < 2*m := by linarith
  have eq : (1-q)*(2*m) = 1 := by unfold q; field_simp; ring
  have h0 : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hu : q ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hp.le)
  have he := half_block h0 (2*m)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  have he' : q^(2*m) * 2 ≤ 1 := by rw [mul_comm (2*(m:ℚ)), eq] at he; norm_num at he; exact he
  have hj : q^(2*m*p) * (2^p) ≤ 1 := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg h0 _) (by norm_num)) he'
  have hs : ∑ v, ((m:ℚ) + hit N v t x) ≤ 2^p * (2*m) := by
    calc
      _ ≤ ∑ _v : V, 2*(m:ℚ) := sum_le_sum fun v _ => by linarith [h v t x]
      _ = (Fintype.card V : ℚ) * (2*m) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp.le
  refine (cost_bound N pos (Nat.cast_nonneg m) h h0 eq hu t (2*m*p) univ x).trans ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left hs (pow_nonneg h0 (2*m*p)),
    mul_le_mul_of_nonneg_right hj hp.le]
end Cover
