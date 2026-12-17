import Heft.Weight

namespace Heft
open Finset

def lattice (a s : ℝ) (k : ℕ) := ∑ j ∈ range k, W (a+j*s)

-- The error for one hinge vanishes except in the cell containing its knot.
private def H (t s : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, max 0 (t-j*s)
private def P (t s : ℝ) := (max 0 t)^2 + s*max 0 t
private def E (t s : ℝ) (k : ℕ) := 2*s*H t s k - P t s

private lemma step (t s : ℝ) (k : ℕ) : H t s (k+1) = H (t-s) s k + max 0 t := by
  rw [H,H,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  push_cast
  ring_nf

private lemma vanish {t s : ℝ} (ht : t ≤ 0) (hs : 0 ≤ s) (k : ℕ) : H t s k = 0 := by
  apply sum_eq_zero
  intro j _
  exact max_eq_left (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs; linarith)

private lemma shrink {t s : ℝ} (ht : s ≤ t) (hs : 0 ≤ s) (k : ℕ) :
    E t s (k+1) = E (t-s) s k := by
  unfold E P
  rw [step, max_eq_right (hs.trans ht), max_eq_right (sub_nonneg.mpr ht)]
  ring

private lemma error {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (t : ℝ) (ht : t ≤ k*s) :
    0 ≤ E t s k ∧ E t s k ≤ s^2/4 := by
  by_cases hn : t ≤ 0
  · simp [E,P,vanish hn hs k,max_eq_left hn]; positivity
  induction k generalizing t with
  | zero => simp at ht; contradiction
  | succ k ih =>
    push_cast at ht
    by_cases h : t ≤ s
    · unfold E P
      rw [step, vanish (sub_nonpos.mpr h) hs, max_eq_right (by linarith : 0 ≤ t)]
      constructor
      · nlinarith [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr h)]
      · nlinarith [sq_nonneg (t - s/2)]
    · rw [shrink (by linarith) hs]
      exact ih (t-s) (by linarith) (by linarith)

private lemma exactH {s : ℝ} (hs : 0 ≤ s) (k q : ℕ) (hq : q ≤ k) :
    E (q*s) s k = 0 := by
  induction q generalizing k with
  | zero => simp [E,P,vanish (le_refl (0:ℝ)) hs]
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      push_cast
      rw [shrink (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hs]) hs,
          show ((q:ℝ)+1)*s-s = q*s by ring]
      exact ih k (by omega)

private def mainTerm (l : List Jump) (a s : ℝ) :=
  (l.map fun z => (z.2:ℝ) * P (z.1-a) s).sum
private def residual (l : List Jump) (a s : ℝ) (k : ℕ) :=
  (l.map fun z => (z.2:ℝ) * E (z.1-a) s k).sum

private lemma decompose (l : List Jump) (a s : ℝ) (k : ℕ) :
    2*s*(∑ j ∈ range k, eval l (a+j*s)) = mainTerm l a s + residual l a s k := by
  induction l with
  | nil => simp [eval,mainTerm,residual]
  | cons z l ih =>
    have he : (∑ j ∈ range k, eval (z::l) (a+j*s)) =
        z.2 * H (z.1-a) s k + ∑ j ∈ range k, eval l (a+j*s) := by
      simp only [eval,H,List.map_cons,List.sum_cons,sum_add_distrib,mul_sum,sub_add_eq_sub_sub]
    rw [he,mul_add,ih]
    simp only [mainTerm,residual,List.map_cons,List.sum_cons,E]
    ring

private lemma constant {a : ℝ} (ha : a ≤ 0) (s : ℝ) :
    mainTerm jumps a s = 249075388800 := by
  have go (l : List Jump) (hl : ∀ z ∈ l, z ∈ jumps) :
      mainTerm l a s = (l.map fun z => (z.2:ℝ) * ((z.1-a)^2 + s*(z.1-a))).sum := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      have hz : 0 ≤ (z.1:ℝ) := by exact_mod_cast (knots z (hl z (by simp))).1
      specialize ih (fun i hi => hl i (by simp [hi]))
      simp only [mainTerm,List.map_cons,List.sum_cons] at *
      rw [ih,P,max_eq_right (by linarith : 0 ≤ (z.1:ℝ)-a)]
  rw [go jumps (fun _ h => h)]
  norm_num [jumps]
  ring

private lemma estimate (a s : ℝ) (k : ℕ) (hs : 0 ≤ s) (hk : 50400 ≤ a+k*s) :
    residual jumps a s k ≤ 530 * (s^2/4) := by
  have go (l : List Jump) (hl : ∀ z ∈ l, z ∈ jumps) :
      residual l a s k ≤ (l.map fun z => max 0 (z.2:ℝ)).sum * (s^2/4) := by
    induction l with
    | nil => simp [residual]
    | cons z l ih =>
      have hz : (z.1:ℝ) ≤ 50400 := by exact_mod_cast (knots z (hl z (by simp))).2.1
      have hb := error hs k (z.1-a) (by linarith)
      specialize ih (fun i hi => hl i (by simp [hi]))
      simp only [residual,List.map_cons,List.sum_cons] at *
      rw [add_mul]
      exact add_le_add (mul_le_mul (le_max_right ..) hb.2 hb.1 (le_max_left ..)) ih
  have sum : (jumps.map fun z => max 0 (z.2:ℝ)).sum = 530 := by norm_num [jumps]
  rw [← sum]
  exact go _ (fun _ h => h)

theorem small {a s : ℝ} (ha : a ≤ s) (hs : 0 ≤ s) (hu : s ≤ 5040)
    (k : ℕ) (hk : 50400 ≤ a+k*s) : s*lattice a s k ≤ (253915366005/2) := by
  have h := decompose jumps (a-s) s (k+1)
  rw [constant (by linarith),sum_range_succ'] at h
  have he : (∑ j ∈ range k, eval jumps (a-s+↑(j+1)*s)) = lattice a s k := by
    apply sum_congr rfl
    intro j _
    rw [show a-s+↑(j+1)*s = a+j*s by push_cast; ring]; rfl
  rw [he,Nat.cast_zero,zero_mul,add_zero,show eval jumps (a-s) = 0 from
    left_zero (sub_nonpos.mpr ha)] at h
  have hb := estimate (a-s) s (k+1) hs (by push_cast; linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hs (show (0:ℝ) ≤ 5040 by norm_num))]

theorem grid (n : ℕ) (hn : 0 < n) :
    (2520/(n:ℝ))*lattice 0 (2520/n) (20*n) = 124537694400 := by
  let s : ℝ := 2520 / n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hres : residual jumps 0 s (20*n) = 0 := by
    apply List.sum_eq_zero
    intro _ ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h0,h1,q,hq⟩ := knots z hz
    have hq' : 0 ≤ q ∧ q ≤ 20 := by omega
    have he : (z.1:ℝ)-0 = ↑(q.toNat*n)*s := by
      rw [hq]; unfold s; push_cast [Int.toNat_of_nonneg hq'.1]
      field_simp
      rw [sub_zero,← Int.cast_natCast, Int.toNat_of_nonneg hq'.1]
    rw [he,exactH (by unfold s; positivity) _ _ (Nat.mul_le_mul_right n (by omega)),mul_zero]
  have h := decompose jumps 0 s (20*n)
  rw [constant le_rfl,hres] at h
  change s*(∑ j ∈ range (20*n), eval jumps (0+j*s)) = _
  linarith
end Heft
