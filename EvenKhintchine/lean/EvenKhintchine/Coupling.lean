import EvenKhintchine.Cube
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Comparing concentration in a translated interval with concentration
near zero by coupling opposite sign choices. -/
noncomputable section
namespace EK.Strip
open Finset Real Cube
variable {n : ℕ} {x y z d A : ℝ} {a : Fin n → ℝ}

def hit (d y : ℝ) := if |y| ≤ d then (1:ℝ) else 0
def prob (a : Fin n → ℝ) (x d : ℝ) := avg (fun s => hit d (value a s-x))

theorem hit_nn (d y : ℝ) : 0 ≤ hit d y := by unfold hit;split <;> norm_num

theorem prob_nn (a : Fin n → ℝ) (x d : ℝ) : 0 ≤ prob a x d :=
  avg_nn fun _ => hit_nn ..

theorem prob_near (h : |x-y|+d ≤ A) :
    prob a x d ≤ prob a y A := by
  apply avg_mono
  intro s
  unfold hit
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exfalso
    apply h2
    rw [show value a s-y = x-y+(value a s-x) by ring]
    exact (abs_add_le ..).trans (by linarith only [h,h1])
  all_goals norm_num

theorem prob_step (a : Fin (n+1) → ℝ) (x d : ℝ) :
    prob a x d = (prob (drop a) (x-a 0) d + prob (drop a) (x+a 0) d)/2 := by
  rw [prob,avg_step]
  simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,
    show ∀ t, a 0 + t - x = t - (x-a 0) by intro t;ring,
    show ∀ t, -a 0 + t - x = t - (x+a 0) by intro t;ring]
  simp only [prob,div_eq_mul_inv,avg_mul',avg_add]

private theorem ordered (ha : |z| ≤ A) (h : |y| ≤ |x|) (hd : A < |x-y|) :
    |y-z| ≤ |x+z| ∨ |x+z-(y-z)| ≤ A := by
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp ha).2
  have h3 := (abs_le.mp h).1
  have h4 := (abs_le.mp h).2
  rcases lt_abs.mp hd with hl|hl
  · have hx : 0 ≤ x := by
      by_contra! he;rw [abs_of_neg he] at h3;linarith
    rw [abs_of_nonneg hx] at h3
    rcases le_total (y-z) (x+z) with h'|h'
    · exact .inl ((abs_le.mpr ⟨by linarith,h'⟩).trans (le_abs_self _))
    · exact .inr (abs_le.mpr ⟨by linarith,by linarith⟩)
  · have hx : x ≤ 0 := by
      by_contra! he;rw [abs_of_pos he] at h4;linarith
    rw [abs_of_nonpos hx] at h4
    rcases le_total (x+z) (y-z) with h'|h'
    · exact .inl ((abs_le.mpr ⟨by linarith,by linarith⟩).trans (neg_le_abs (x+z)))
    · exact .inr (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- The shift in the larger interval may be any center closer to the origin. -/
theorem interval_coupling (ha : ∀ i, |a i| ≤ A) (hA : 0 ≤ A) (h : |y| ≤ |x|) (d : ℝ) :
    prob a x d ≤ prob a y (d+A) := by
  induction n generalizing x y with
  | zero =>
    apply avg_mono
    intro s
    simp only [value,Finset.univ_eq_empty,sum_empty,zero_sub,hit,abs_neg]
    split_ifs <;> linarith
  | succ n ih =>
    rcases le_or_gt |x-y| A with hl|hl
    · exact prob_near (by linarith)
    have ha' : ∀ i, |drop a i| ≤ A := fun i => ha i.succ
    have hh (z : ℝ) (hz : |z| ≤ A) :
        prob (drop a) (x+z) d ≤ prob (drop a) (y-z) (d+A) := by
      rcases ordered hz h hl with h'|h'
      · exact ih ha' h'
      · exact prob_near (by linarith)
    rw [prob_step,prob_step,add_comm (prob _ (y-a 0) _)]
    have hs := hh (-a 0) (by rw [abs_neg];exact ha 0)
    rw [sub_neg_eq_add,← sub_eq_add_neg] at hs
    exact div_le_div_of_nonneg_right (add_le_add hs (hh _ (ha 0))) (by norm_num)

def P (a : Fin n → ℝ) := prob a 0 (4/5)
def cell (k : ℕ) := ((k:ℝ)+1/2)/6
def bucket (k : ℕ) (x : ℝ) := hit (1/12) (x-cell k) + hit (1/12) (x+cell k)

theorem bucket_bound (ha : ∀ i, |a i| ≤ 5/7) (k : ℕ) :
    avg (fun s => bucket k (value a s)) ≤ 2 * P a := by
  have h (x : ℝ) : prob a x (1/12) ≤ P a :=
    (interval_coupling ha (by norm_num) (by rw [abs_zero];exact abs_nonneg _) _).trans
      (prob_near (by norm_num))
  simp only [bucket,avg_add]
  have hh := h (-cell k)
  simp only [prob,sub_neg_eq_add] at hh
  exact (add_le_add (h (cell k)) hh).trans_eq (two_mul _).symm

end EK.Strip
