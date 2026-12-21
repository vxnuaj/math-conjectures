import EvenKhintchine.Moment

/-! Exact fourth moments and averaging on the sign cube. -/
noncomputable section
namespace EK.Cube
open Finset Real
variable {n : ℕ}

abbrev Signs (n : ℕ) := Fin n → Bool
def avg (f : Signs n → ℝ) : ℝ := (∑ b, f b)/2^n

theorem avg_const (x : ℝ) : avg (n:=n) (fun _ => x) = x := by
  simp [avg]

theorem avg_congr {f g : Signs n → ℝ} (h : ∀ b, f b = g b) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : Signs n → ℝ} (h : ∀ b, f b ≤ g b) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun b _ => h b) (by positivity)

theorem avg_nn {f : Signs n → ℝ} (h : ∀ b, 0 ≤ f b) : 0 ≤ avg f :=
  (avg_const 0).symm.le.trans (avg_mono h)

theorem avg_add (f g : Signs n → ℝ) :
    avg (fun b => f b+g b) = avg f+avg g := by rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (f g : Signs n → ℝ) :
    avg (fun b => f b-g b) = avg f-avg g := by rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul (x : ℝ) (f : Signs n → ℝ) :
    avg (fun b => x*f b) = x * avg f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_mul' (x : ℝ) (f : Signs n → ℝ) :
    avg (fun b => f b*x) = avg f * x := by rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

theorem avg_sum {ι : Type*} [Fintype ι] (f : ι → Signs n → ℝ) :
    avg (fun b => ∑ j, f j b) = ∑ j, avg (f j) := by
  simp only [avg,div_eq_mul_inv,← sum_mul];rw [sum_comm]

theorem avg_step (f : Signs (n+1) → ℝ) :
    avg f = avg (fun b : Signs n => (f (Fin.cons true b) + f (Fin.cons false b))/2) := by
  have he : (∑ b, f b) = (∑ b : Signs n, f (Fin.cons true b)) +
      (∑ b : Signs n, f (Fin.cons false b)) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool]
    rfl
  simp only [avg,he,div_eq_mul_inv,← sum_mul,sum_add_distrib,pow_succ, mul_inv_rev]
  ring

theorem avg_zero {f : Signs n → ℝ} (h : ∀ b, 0 ≤ f b) (he : avg f = 0) :
    ∀ b, f b = 0 := by
  have h' := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  exact fun b => (sum_eq_zero_iff_of_nonneg (fun b _ => h b)).mp h' b (mem_univ _)

def energy (a : Fin n → ℝ) := ∑ i, a i^2
def pairing (a b : Fin n → ℝ) := ∑ i, a i*b i
def drop (a : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => a i.succ

theorem energy_nn (a : Fin n → ℝ) : 0 ≤ energy a := by unfold energy;positivity

theorem avg_sq (a : Fin n → ℝ) : avg (fun s => value a s ^ 2) = energy a := by
  simpa only [moment,rpow_two,sq_abs,avg,energy] using second a

theorem avg_pow (a : Fin n → ℝ) (p : ℝ) :
    avg (fun s => (value a s ^ 2) ^ (p/2)) = moment a p := by
  apply avg_congr
  intro s
  rw [← sq_abs,← rpow_natCast_mul (abs_nonneg _)]
  norm_num;ring_nf

theorem value_cons (a : Fin (n+1) → ℝ) (s : Signs n) (b : Bool) :
    value a (Fin.cons b s) = a 0*sign b + value (drop a) s := by
  simp [value,drop,Fin.sum_univ_succ]

theorem energy_step (a : Fin (n+1) → ℝ) :
    energy a = a 0^2 + energy (drop a) := Fin.sum_univ_succ _

theorem pairing_step (a b : Fin (n+1) → ℝ) :
    pairing a b = a 0*b 0 + pairing (drop a) (drop b) := Fin.sum_univ_succ _

theorem avg_pair (a b : Fin n → ℝ) :
    avg (fun s => value a s * value b s) = pairing a b := by
  induction n with
  | zero => simp [avg,value,pairing]
  | succ n ih =>
    rw [avg_step,pairing_step,← ih,← avg_const (n:=n) (a 0 * b 0),← avg_add]
    apply avg_congr
    intro s
    simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false]
    ring

theorem mixed_fourth (a b : Fin n → ℝ) :
    avg (fun s => value a s ^ 2 * value b s ^ 2) =
    energy a * energy b + 2*pairing a b^2 - 2*∑ i, a i^2*b i^2 := by
  induction n with
  | zero => simp [avg,value,pairing,energy]
  | succ n ih =>
    let x := drop a
    let y := drop b
    have he : avg (fun s => value a s ^ 2 * value b s ^ 2) =
        avg (fun s => value x s ^ 2 * value y s ^ 2) + a 0^2*energy y +
        b 0^2*energy x + 4*a 0*b 0*pairing x y + a 0^2*b 0^2 := by
      rw [avg_step,← avg_sq,← avg_sq,← avg_pair,← avg_const (n:=n) (a 0^2*b 0^2)]
      simp only [← avg_mul,← avg_add]
      apply avg_congr
      intro s
      simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false,x,y]
      ring
    rw [he,ih,energy_step,energy_step b,pairing_step,Fin.sum_univ_succ (n:=n)]
    change _ = (a 0^2+energy x)*(b 0^2+energy y) +
      2*(a 0*b 0+pairing x y)^2 - 2*(a 0^2*b 0^2+∑ i, x i^2*y i^2)
    ring

theorem avg_fourth (a : Fin n → ℝ) :
    avg (fun s => value a s ^ 4) = 3 * energy a ^ 2 - 2 * ∑ i, a i^4 := by
  have hh (x : ℝ) : x^2*x^2 = x^4 := by ring
  simpa only [hh,pairing,← sq,energy] using (mixed_fourth a a).trans
    (show _ = 3 * energy a ^ 2 - 2 * ∑ i, a i^2*a i^2 by
      rw [show pairing a a = energy a by simp [pairing,energy,sq]];ring)

end EK.Cube
