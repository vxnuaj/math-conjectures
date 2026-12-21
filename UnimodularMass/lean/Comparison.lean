import Scalar

noncomputable section
open Finset Real
namespace Mass

theorem Site.secant {l u : ℤ} {f : ℤ → ℝ} (s : Site f l u)
    {k : ℤ} (a : l ≤ k) (b : k < u) {i : ℤ} (hi : l ≤ i) (hu : i ≤ u) :
    log (f i) ≤ log (f k) + ((i:ℝ)-k) * (log (f (k+1))-log (f k)) := by
  have slope (x y : ℤ) (hx : l ≤ x) (hy : y < u) (h : x ≤ y) :
      log (f (y+1)) - log (f y) ≤ log (f (x+1)) - log (f x) := by
    rcases h.eq_or_lt with rfl|less
    · exact le_rfl
    have e := s.balance (x+1) y (by omega) (by omega) hy
    rw [add_sub_cancel_right] at e
    have p := s.pos x hx (by omega)
    have q := s.pos (x+1) (by omega) (by omega)
    have r := s.pos y (by omega) hy.le
    have t := s.pos (y+1) (by omega) (by omega)
    have z := log_le_log (mul_pos p t) e
    rw [log_mul p.ne' t.ne', log_mul q.ne' r.ne'] at z
    linarith
  rcases le_total k i with h|h
  · induction i,h using Int.leInduction with
    | base => simp
    | succ i h ih =>
      push_cast
      linarith [slope k i a (by omega) h, ih (by omega) (by omega)]
  · induction i,h using Int.leInductionDown with
    | base => simp
    | pred i h ih =>
      have e := slope (i-1) k hi b (by omega)
      rw [sub_add_cancel] at e
      push_cast
      linarith [e,ih (by omega) (by omega)]

theorem Site.minimum {l u : ℤ} {f : ℤ → ℝ} (s : Site f l u)
    (a : 1 ≤ f l) (b : 1 ≤ f u) (i : ℤ) (hi : l ≤ i) (hu : i ≤ u) : 1 ≤ f i := by
  rcases hu.eq_or_lt with rfl|lt
  · exact b
  have h := s.secant hi lt (le_refl _) (hi.trans hu)
  have g := s.secant hi lt (hi.trans hu) (le_refl _)
  have e : 0 ≤ log (f i) := by
    rcases le_total 0 (log (f (i+1)) - log (f i)) with he|he
    · have hn : (l:ℝ)-i ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hi)
      linarith [log_nonneg a, mul_nonpos_of_nonpos_of_nonneg hn he]
    · have hn : 0 ≤ (u:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hu)
      linarith [log_nonneg b, mul_nonpos_of_nonneg_of_nonpos hn he]
  simpa only [exp_zero] using (le_log_iff_exp_le (s.pos _ hi hu)).mp e

theorem ratioComparison (S : Finset ℤ) (p q f : ℤ → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) (hq : ∀ i ∈ S, q i = p i * f i)
    (interval : ∀ i j k : ℤ, i ≤ j → j ≤ k → 0 < f i → 0 < f k → 0 < f j)
    (lc : ∀ j, f (j-1) * f (j+1) ≤ f j ^ 2)
    (one : ∑ i ∈ S, q i = ∑ i ∈ S, p i)
    (mean : ∑ i ∈ S, (i:ℝ) * q i = ∑ i ∈ S, (i:ℝ) * p i) :
    ∑ i ∈ S, (i:ℝ)^2 * q i ≤ ∑ i ∈ S, (i:ℝ)^2 * p i := by
  let T := S.filter fun i => 1 ≤ f i
  have out (i : ℤ) (hi : i ∈ S) (h : i ∉ T) : q i ≤ p i := by
    rw [hq i hi]
    exact mul_le_of_le_one_right (hp i hi).le (le_of_not_ge fun e => h (mem_filter.mpr ⟨hi,e⟩))
  by_cases ne : T.Nonempty
  · let a := T.min' ne
    let b := T.max' ne
    have ha : 1 ≤ f a := (mem_filter.mp (min'_mem T ne)).2
    have hb : 1 ≤ f b := (mem_filter.mp (max'_mem T ne)).2
    have h : Site f a b := ⟨fun j l u => interval a j b l u (zero_lt_one.trans_le ha)
      (zero_lt_one.trans_le hb), fun j _ _ => lc j⟩
    apply crossing S Int.cast p q a b one mean
    intro i hi
    by_cases c : a ≤ i ∧ i ≤ b
    · have cp : p i ≤ q i := by
        rw [hq i hi]
        exact le_mul_of_one_le_right (hp i hi).le (h.minimum ha hb i c.1 c.2)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by exact_mod_cast c.1)) (sub_nonpos.mpr (by exact_mod_cast c.2)))
          (sub_nonneg.mpr cp)
    · have nc : i ∉ T := fun e => c ⟨min'_le _ _ e,le_max' _ _ e⟩
      apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr (out i hi nc))
      have ab : a ≤ b := min'_le _ _ (max'_mem T ne)
      rcases lt_or_ge i a with e|e
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e.le))
          (sub_nonpos.mpr (by exact_mod_cast e.le.trans ab))
      · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast e))
          (sub_nonneg.mpr (by exact_mod_cast (show b ≤ i by omega)))
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (out i hi (fun e => ne ⟨i,e⟩))
      (sq_nonneg _)

variable {n r : ℕ}

theorem tiltedComparison {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {l u : Vec n} {w : Fin n → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (b d : Vec r) (a t : ℝ) (S : Finset ℤ) (p q : ℤ → ℝ)
    (hp : ∀ i ∈ S, 0 < p i)
    (hq : ∀ i ∈ S, q i = p i * (exp (a + t*i) * count A l u w (line b d i)))
    (one : ∑ i ∈ S, q i = ∑ i ∈ S, p i)
    (mean : ∑ i ∈ S, (i:ℝ) * q i = ∑ i ∈ S, (i:ℝ) * p i) :
    ∑ i ∈ S, (i:ℝ)^2 * q i ≤ ∑ i ∈ S, (i:ℝ)^2 * p i := by
  refine ratioComparison S p q (fun i => exp (a+t*i) * count A l u w (line b d i))
    hp hq ?_ ?_ one mean
  · intro i j k hij hjk
    simp only [mul_pos_iff_of_pos_left (exp_pos _)]
    exact lineInterval tu s b d i j k hij hjk
  · intro i
    rw [mul_mul_mul_comm, ← exp_add, mul_pow, ← exp_nat_mul,
      show a + t * ((i-1:ℤ):ℝ) + (a + t * ((i+1:ℤ):ℝ)) = (↑(2:ℕ):ℝ) * (a+t*i) by
        push_cast; ring]
    exact mul_le_mul_of_nonneg_left (lineLC tu s b d i) (exp_pos _).le
end Mass
