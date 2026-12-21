import EvenKhintchine.SimplexShape
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section
namespace EK.Simplex
open Real Set
variable {n : ℕ} {p q a t : ℝ}

def alpha (n : ℕ) : ℝ := ((n:ℝ)-2)/n
def den (a t : ℝ) := 2*(1+a*t^2)
def top (a p t : ℝ) := (1+a*t)^p + (1-a*t)^p + 2*a*(1-a)^(p-1)*t^p
def path (a p t : ℝ) := top a p t/(den a t)^(p/2)
def H (a t q : ℝ) :=
  (1-t)*(1+a*t)^q - (1+t)*(1-a*t)^q + 2*(1-a)^q*t^q

theorem alpha_mem (hn : 3 ≤ n) : alpha n ∈ Ioo (0:ℝ) 1 := by
  have h1 : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold alpha
  rw [mem_Ioo,div_lt_iff₀ (by positivity)]
  exact ⟨div_pos (by linarith) (by positivity),by linarith⟩

theorem alpha_half (hn : 4 ≤ n) : 1/2 ≤ alpha n := by
  have h1 : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [alpha,le_div_iff₀ (by positivity)]
  linarith

theorem alpha_rel (hn : 3 ≤ n) : ((n:ℝ)-2)*(1-alpha n) = 2*alpha n := by
  have h0 : 0 < (n:ℝ) := by positivity
  unfold alpha;field_simp;ring

theorem den_pos (ha : 0 ≤ a) (t : ℝ) : 0 < den a t := by unfold den;positivity

theorem right_pos (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ≤ 1) : 0 < 1-a*t := by
  nlinarith [ha.1,ha.2]

theorem path_cont (ha : 0 < a) (hp : 2 < p) : Continuous (path a p) := by
  unfold path top
  unfold den
  fun_prop (disch := first | positivity | linarith | right;linarith | intro;positivity)

theorem path_deriv (ha : a ∈ Ioo (0:ℝ) 1) (hp : 2 < p) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (path a p) (c*H a t (p-1)) t := by
  have h1 := ha.1
  have h2 := ht.1
  have h3 : 0 < 1+a*t := by positivity
  have h4 := right_pos ha ht.2.le
  have hd := den_pos h1.le t
  have h5 : 0 < den a t ^ (p/2) := by positivity
  let B := den a t ^ (p/2)
  have d0 : HasDerivAt (den a) (4*a*t) t := by
    convert! ((((hasDerivAt_id' t).pow 2).const_mul a).const_add 1).const_mul 2 using 1
    ring
  have d1 : HasDerivAt (fun t => den a t ^ (p/2)) (2*p*a*t*B/den a t) t := by
    convert! d0.rpow_const (p:=p/2) (Or.inl hd.ne') using 1
    rw [rpow_sub_one hd.ne'];unfold B;ring
  have d2 : HasDerivAt (top a p)
      (p*a*((1+a*t)^(p-1)-(1-a*t)^(p-1)+2*(1-a)^(p-1)*t^(p-1))) t := by
    have b := (hasDerivAt_id' t).const_mul a
    convert! (((b.const_add 1).rpow_const (p:=p) (Or.inr (by linarith))).add
      ((b.const_sub 1).rpow_const (p:=p) (Or.inr (by linarith)))).add
      ((hasDerivAt_rpow_const (x:=t) (p:=p) (Or.inl h2.ne')).const_mul
        (2*a*(1-a)^(p-1))) using 1
    ring
  refine ⟨2*p*a/(den a t*B),by unfold B;positivity,?_⟩
  convert! d2.div d1 h5.ne' using 1
  have he (x : ℝ) (hx : 0 < x) : x ^ p = x^(p-1)*x := by
    rw [rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne']
  unfold top H
  rw [he _ h3,he _ h4,he _ h2]
  change _ = (_*B-_*_)/B^2
  have hb : 0 < B := h5
  field_simp
  unfold den
  ring

theorem H_one (a t : ℝ) : H a t 1 = 0 := by simp [H];ring

theorem H_two (a t : ℝ) :
    H a t 2 = 2*t*(1-t)*(2*a-1+a^2*t) := by simp only [H,rpow_two];ring

theorem H_three (t : ℝ) : H (alpha 3) t 3 = 0 := by
  have h (x : ℝ) : x^(3:ℝ) = x^3 := by norm_cast
  simp only [H,h,alpha]
  push_cast;ring

theorem H_end (a q : ℝ) : H a 1 q = 0 := by simp [H];ring
end EK.Simplex
