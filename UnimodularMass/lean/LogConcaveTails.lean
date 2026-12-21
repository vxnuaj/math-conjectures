import ExpandedLocal

/-! Section 5. Derive the second-moment assumption from the mass, interval
and adjacent log-concavity conditions alone. This check imports the expanded
local statement and does not alter any of the proof libraries. -/
noncomputable section
open Filter Real Matrix
open scoped Matrix
namespace TailCheck

/-- A summable nonnegative log-concave sequence without internal zeros
is bounded by a geometric progression on a final segment. An identically
zero half-line and a terminal drop to zero are both allowed. -/
theorem geometric (f : ℕ → ℝ) (nn : ∀ n, 0 ≤ f n) (sum : Summable f)
    (interval : ∀ a b c, a ≤ b → b ≤ c → 0 < f a → 0 < f c → 0 < f b)
    (lc : ∀ n, f n * f (n+2) ≤ f (n+1)^2) :
    ∃ N : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, f (n+N) ≤ f N * q^n := by
  by_cases drop : ∃ N, f (N+1) < f N
  · obtain ⟨N,hN⟩ := drop
    have pos := (nn _).trans_lt hN
    let q := f (N+1) / f N
    have q0 : 0 ≤ q := div_nonneg (nn _) pos.le
    have q1 : q < 1 := (div_lt_one pos).2 hN
    have step (n : ℕ) : f (n+N+1) ≤ f (n+N) * q := by
      induction n with
      | zero =>
        rw [zero_add, show f N * q = f (N+1) from mul_div_cancel₀ _ pos.ne']
      | succ n ih =>
        rw [Nat.succ_add]
        by_cases a : 0 < f (n+N+2)
        · have b := interval N (n+N) (n+N+2) (by omega) (by omega) pos a
          apply (mul_le_mul_iff_right₀ b).mp
          calc
            f (n+N) * f (n+N+2) ≤ f (n+N+1)^2 := lc _
            _ ≤ f (n+N+1) * (f (n+N) * q) := by
              rw [sq]
              exact mul_le_mul_of_nonneg_left ih (nn _)
            _ = _ := by ring
        · exact (le_of_not_gt a).trans (mul_nonneg (nn _) q0)
    refine ⟨N,q,q0,q1,?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih q0)
  · have mono := monotone_nat_of_le_succ (f := f)
      (fun n => le_of_not_gt (fun e => drop ⟨n,e⟩))
    refine ⟨0,0,le_rfl,zero_lt_one,fun n => ?_⟩
    exact (ge_of_tendsto sum.tendsto_atTop_zero
      ((eventually_ge_atTop (n+0)).mono fun _ h => mono h)).trans
        (mul_nonneg (nn 0) (pow_nonneg le_rfl _))

theorem halfMoment (f : ℕ → ℝ) (nn : ∀ n, 0 ≤ f n) (sum : Summable f)
    (interval : ∀ a b c, a ≤ b → b ≤ c → 0 < f a → 0 < f c → 0 < f b)
    (lc : ∀ n, f n * f (n+2) ≤ f (n+1)^2) :
    Summable fun n : ℕ => (n:ℝ)^2 * f n := by
  obtain ⟨N,q,q0,q1,bd⟩ := geometric f nn sum interval lc
  have hq : ‖q‖ < 1 := by rwa [norm_eq_abs, abs_of_nonneg q0]
  have s := ((summable_pow_mul_geometric_of_norm_lt_one 2 hq).mul_left 2).add
    ((summable_geometric_of_lt_one q0 q1).mul_left (2*(N:ℝ)^2))
  apply (summable_nat_add_iff N).mp
  refine (s.mul_left (f N)).of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (nn _)) ?_
  intro n
  rw [Nat.cast_add]
  calc
    _ ≤ ((n:ℝ)+N)^2 * (f N * q^n) := mul_le_mul_of_nonneg_left (bd n) (sq_nonneg _)
    _ ≤ (2*(n:ℝ)^2+2*(N:ℝ)^2) * (f N * q^n) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-N)])
        (mul_nonneg (nn _) (pow_nonneg q0 n))
    _ = _ := by ring

theorem automatic (p : ℤ → ℝ) (nn : ∀ k, 0 ≤ p k) (total : HasSum p 1)
    (interval : ∀ a b c, a ≤ b → b ≤ c → 0 < p a → 0 < p c → 0 < p b)
    (lc : ∀ j, p (j-1) * p (j+1) ≤ p j ^ 2) :
    Summable fun k : ℤ => (k:ℝ)^2 * p k := by
  obtain ⟨right,left⟩ := summable_int_iff_summable_nat_and_neg.mp total.summable
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simp only [Int.cast_natCast]
    refine halfMoment (fun n => p n) (fun _ => nn _) right ?_ ?_
    · intro a b c u v
      exact interval _ _ _ (by omega) (by omega)
    · intro n
      simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_right,
        show (n:ℤ)+1+1 = (n:ℤ)+2 by omega] using lc ((n:ℤ)+1)
  · simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
    refine halfMoment (fun n => p (-(n:ℤ))) (fun _ => nn _) left ?_ ?_
    · intro a b c u v x y
      exact interval _ _ _ (by omega) (by omega) y x
    · intro n
      have h := lc (-((n+1:ℕ):ℤ))
      rw [show -((n+1:ℕ):ℤ)-1 = -((n+2:ℕ):ℤ) by omega,
          show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega, mul_comm] at h
      exact h

open ReviewLocal

/-- The pointwise and centered bounds on possibly unbounded site masses.
No moment hypothesis is needed, and only the second part uses centering. -/
theorem localBounds {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (p : Fin n → ℤ → ℝ) (tu : A.IsTotallyUnimodular)
    (nn : ∀ i k, 0 ≤ p i k) (total : ∀ i, HasSum (p i) 1)
    (interval : ∀ i a b c, a ≤ b → b ≤ c → 0 < p i a → 0 < p i c → 0 < p i b)
    (lc : ∀ i j, p i (j-1) * p i (j+1) ≤ p i j ^ 2) :
    input A p ∧ (∀ y, image A p y ≤ 2^r / √(reg A p).det) ∧
    ∀ b, centered A p b →
      ((4*π*exp 1)^(-(r:ℝ)/2) ≤ C^(-(r:ℝ)/2) ∧
      C^(-(r:ℝ)/2) ≤ √(reg A p).det * image A p b ∧
      √(reg A p).det * image A p b ≤ √(reg A p).det * (⨆ y, image A p y) ∧
      √(reg A p).det * (⨆ y, image A p y) ≤ 2^r ∧ (2:ℝ)^r ≤ 8^r) ∧
      0 < image A p b ∧ ∃ q d, output A p b q d ∧
      d ≤ min ((log (reg A p).det + r * log C)/2) (H (image A p) + loss A p b) ∧
      d ≤ min ((log (reg A p).det + r * log C)/2)
        ((log (reg A p).det + r * log (2*π*exp 1))/2 + loss A p b) := by
  have sites : Sites p := ⟨nn,total,interval,lc,fun i =>
    automatic (p i) (nn i) (total i) (interval i) (lc i)⟩
  exact ⟨convergence sites, upper sites tu, fun _ hb =>
    ⟨scaled sites tu hb, (chooseBound sites tu hb).2⟩⟩

/-- The same input conversion for a box-integral center of any integer matrix. -/
theorem boxBounds {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (p : Fin n → ℤ → ℝ) (b : Fin r → ℤ)
    (nn : ∀ i k, 0 ≤ p i k) (total : ∀ i, HasSum (p i) 1)
    (interval : ∀ i a b c, a ≤ b → b ≤ c → 0 < p i a → 0 < p i c → 0 < p i b)
    (lc : ∀ i j, p i (j-1) * p i (j+1) ≤ p i j ^ 2)
    (hb : centered A p b) (hi : cuts A p b) :
    input A p ∧ 0 < image A p b ∧ ∃ q d, output A p b q d ∧
      H (product p) - H (image A p) - loss A p b ≤ H q ∧
      H (product p) - H q ≤ H (image A p) + loss A p b ∧
      d ≤ H (image A p) + loss A p b ∧
      H (image A p) + loss A p b ≤
        (log (reg A p).det + r * log (2*π*exp 1))/2 + loss A p b :=
  dimensional ⟨nn,total,interval,lc,fun i =>
    automatic (p i) (nn i) (total i) (interval i) (lc i)⟩ hb hi

end TailCheck
