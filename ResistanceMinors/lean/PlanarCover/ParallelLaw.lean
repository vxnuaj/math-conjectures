module
public import PlanarCover.Rope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Bounds for every integer parameter from parallel branches. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Strip

variable {k s q : ℕ} {m : ℚ}

lemma Scaled.copies (u : Scaled k s q m) (two : 2 ≤ k) (sub : s ≤ k) (i : ℕ) :
    Scaled (max k ((i+1)*s)) ((i+1)*s) q (((i:ℚ)+1)*m) := by
  induction i with
  | zero => simpa [max_eq_left sub] using u
  | succ i ih =>
    have v := ih.parallel u (two.trans (le_max_left _ _)) two
    rw [Nat.succ_mul (i+1),Nat.cast_succ,add_mul ((i:ℚ)+1),one_mul]
    rwa [show max (max (max k ((i+1)*s)) k) ((i+1)*s+s) =
        max k ((i+1)*s+s) by omega] at v

lemma Scaled.many (u : Scaled k s q m) (two : 2 ≤ k) (sub : s ≤ k)
    {i : ℕ} (hi : 0 < i) : Scaled (max k (i*s)) (i*s) q (i*m) := by
  cases i with
  | zero => omega
  | succ j => simpa using u.copies two sub j

lemma paths (hk : 2 ≤ k) (q r : ℕ) : Scaled k k q (k*c r) := by
  simpa [max_eq_right hk] using (path q r).many (by decide) (by decide) (by omega : 0 < k)

lemma mixed (hk : 4 ≤ k) (q r : ℕ) :
    Scaled k k q (((k/2:ℕ):ℚ)*mass r+((k%2:ℕ):ℚ)*c r) := by
  have u := (strip q r).many (by decide) (by decide) (by omega : 0 < k/2)
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with e|e
  · rw [max_eq_right (by omega : 4 ≤ k/2*2),show k/2*2 = k by omega] at u
    simpa [e] using u
  · have v := u.parallel (path q r) (by omega) (by decide)
    rw [show max (max (max 4 (k/2*2)) 2) (k/2*2+1) = k by omega,
       show k/2*2+1 = k by omega] at v
    simpa [e] using v

lemma limit (x y : ℝ) (py : 0 ≤ y)
    (h : ∀ r, x+y*(c r:ℝ) ≤ optimum k) : x+2*y ≤ optimum k := by
  by_contra! z
  obtain ⟨r,t⟩ := exists_nat_gt (y/(x+2*y-optimum k))
  have p : ((r:ℝ)+1)*(2-(c r:ℝ)) ≤ 1 := by exact_mod_cast (c_bounds r).2.2
  have b := (div_lt_iff₀ (sub_pos.mpr z)).mp t
  linarith only [b,z,mul_le_mul_of_nonneg_left p py,
    mul_le_mul_of_nonneg_left (h r) (by positivity : 0 ≤ (r:ℝ)+1)]

theorem path_bound (hk : 2 ≤ k) : 2*(k:ℝ) ≤ optimum k := by
  rw [← zero_add (2*(k:ℝ))]
  apply limit _ _ (by positivity)
  intro r
  have v := arbitrary_length (by omega : 0 < k) le_rfl (fun q => paths hk q r)
  simpa using v

theorem mixed_bound (hk : 4 ≤ k) :
    5*((k/2:ℕ):ℝ)+2*((k%2:ℕ):ℝ) ≤ optimum k := by
  have h := limit (k := k) ((k/2:ℕ):ℝ) (2*((k/2:ℕ):ℝ)+((k%2:ℕ):ℝ)) (by positivity)
  apply le_trans (by ring_nf; exact le_rfl) (h ?_)
  intro r
  have v := arbitrary_length (by omega : 0 < k) le_rfl (fun q => mixed hk q r)
  unfold mass at v
  push_cast at v
  linarith only [v]

end Cover.Voltage.Parallel
end
