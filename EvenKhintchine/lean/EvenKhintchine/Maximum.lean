import EvenKhintchine.Reduction
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace EK
open Finset Filter Topology
variable {n : ℕ} {p : ℝ}

def fourth (a : Fin n → ℝ) := ∑ i, a i^4
def eta (p : ℝ) := (p-2)/10000
def objective (p : ℝ) (a : Fin n → ℝ) := moment a p + eta p * fourth a
def Maximal (p : ℝ) (a : Fin n → ℝ) : Prop :=
  ∑ i, a i^2 = 1 ∧ ∀ b : Fin n → ℝ, ∑ i, b i^2 = 1 → objective p b ≤ objective p a

theorem maximum (hn : 0 < n) (hp : 2 < p) : ∃ a : Fin n → ℝ, Maximal p a := by
  let S := {a : Fin n → ℝ | ∑ i, a i^2 = 1}
  have hs : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    intro a ha
    have h (i) : a i ^ 2 ≤ 1 :=
      (single_le_sum (f:= fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq ha
    exact ⟨fun i => by change -1 ≤ a i; nlinarith [h i],
      fun i => by change a i ≤ 1; nlinarith [h i]⟩
  have hc : Continuous (objective p (n := n)) := by
    have hp' : 0 ≤ p := by linarith
    unfold objective moment value fourth
    fun_prop (disch := first | positivity | right; exact hp')
  obtain ⟨a,ha,hm⟩ := hs.exists_isMaxOn ⟨flat n, flat_unit hn⟩ hc.continuousOn
  exact ⟨a,ha,fun _ h => hm h⟩

theorem fourth_defect (hn : 0 < n) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    defect a = fourth a - 1/(n:ℝ) := by
  unfold defect fourth
  simp_rw [sub_sq, ← pow_mul, show 2*2 = (4:ℕ) by decide]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ha, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem transfer_max (hn : 0 < n) (he : Even n) (hp : 2 < p)
    (law : ScaleLaw p μ) (h : Comparisons n p μ)
    (exclude : ∀ a : Fin n → ℝ, Maximal p a → Good a) : Stability n p := by
  obtain ⟨b,hb⟩ := maximum hn hp
  have hh := good_bound hn he law h b hb.1 (exclude b hb)
  intro a ha
  have hd := hb.2 a ha
  rw [fourth_defect hn a ha]
  rw [fourth_defect hn b hb.1] at hh
  unfold objective eta at hd
  linarith

def derivPower (p x : ℝ) := x * (x^2) ^ (p/2-1)
private theorem power_diff {f : ℝ → ℝ} {u : ℝ} (h : HasDerivAt f u 0) (hp : 2 < p) :
    HasDerivAt (fun t => |f t| ^ p) (p*u*derivPower p (f 0)) 0 := by
  have hi := (h.fun_pow 2).rpow_const (p:=p/2) (Or.inr (by linarith))
  have hh (x : ℝ) : (x^2) ^ (p/2) = |x| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    push_cast
    rw [show 2*(p/2)=p by ring]
  simp only [hh, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hi
  convert hi using 1
  unfold derivPower
  ring

def move (a : Fin n → ℝ) (i : Fin n) (t : ℝ) (j : Fin n) :=
  a j + if j = i then t else 0

theorem move_value (a : Fin n → ℝ) (i : Fin n) (t : ℝ) (b : Fin n → Bool) :
    value (move a i t) b = value a b + t * sign (b i) := by
  simp [value, move, add_mul, sum_add_distrib, ite_mul]

theorem move_pow (a : Fin n → ℝ) (i : Fin n) (t : ℝ) (m : ℕ) :
    ∑ j, move a i t j ^ m = (∑ j, a j ^ m) - a i ^ m + (a i+t)^m := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => a j^m) (mem_univ i),
    add_sub_cancel_right]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp [move, (mem_erase.mp hj).1]
  · simp [move]

def mixed (p : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  (∑ b, sign (b i) * derivPower p (value a b)) / 2^n

theorem move_deriv (a : Fin n → ℝ) (i : Fin n) (hp : 2 < p) :
    HasDerivAt (fun t => moment (move a i t) p) (p*mixed p a i) 0 := by
  have ht (b : Fin n → Bool) : HasDerivAt (fun t => |value (move a i t) b| ^ p)
      (p * (sign (b i) * derivPower p (value a b))) 0 := by
    simp_rw [move_value]
    simpa [mul_assoc] using power_diff
      (((hasDerivAt_id' (0:ℝ)).mul_const (sign (b i))).const_add (value a b)) hp
  unfold mixed
  rw [← mul_div_assoc, mul_sum]
  exact (HasDerivAt.fun_sum (u:=univ) (fun b _ => ht b)).div_const _

def normalized (a : Fin n → ℝ) (p : ℝ) (r : ℝ) :=
  moment a p / r^(p/2) + eta p * (fourth a / r^2)

private theorem unit_normalize (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (hs : ∑ i, a i^2 = r) :
    ∑ i, (a i / Real.sqrt r)^2 = 1 ∧
    objective p (fun i => a i / Real.sqrt r) = normalized a p r := by
  constructor
  · simp_rw [div_pow, Real.sq_sqrt hr.le, ← sum_div, hs, div_self hr.ne']
  have hv (b : Fin n → Bool) : value (fun i => a i / Real.sqrt r) b = value a b / Real.sqrt r := by
    simp [value, div_mul_eq_mul_div, sum_div]
  unfold objective normalized moment fourth
  simp_rw [hv, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _), div_pow, ← sum_div]
  rw [show Real.sqrt r ^ 4 = r^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hr.le],
    Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, show 1/2*p=p/2 by ring]
  ring

theorem stationarity_near (hp : 2 < p) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1)
    (hm : ∀ᶠ b in 𝓝 a, ∑ j, b j^2 = 1 → objective p b ≤ objective p a) (i : Fin n) :
    p * mixed p a i + 4*eta p*a i^3 =
      a i * (p*moment a p + 4*eta p*fourth a) := by
  let r := fun t : ℝ => 1 - a i ^ 2 + (a i + t)^2
  have h0 : r 0 = 1 := by simp [r]
  have m0 : move a i 0 = a := by ext; simp [move]
  have hr : HasDerivAt r (2*a i) 0 := by
    simpa [r] using (((hasDerivAt_id' (0:ℝ)).const_add (a i)).fun_pow 2).const_add (1-a i^2)
  have hf : HasDerivAt (fun t => fourth (move a i t)) (4*a i^3) 0 := by
    unfold fourth
    simp_rw [move_pow]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (a i)).fun_pow 4).const_add
      ((∑ j, a j ^ 4)-a i^4)
  have hx : IsLocalMax (fun t => normalized (move a i t) p (r t)) 0 := by
    show ∀ᶠ t in 𝓝 (0:ℝ), normalized (move a i t) p (r t) ≤ normalized (move a i 0) p (r 0)
    have hn : Tendsto (fun t j => move a i t j / Real.sqrt (r t)) (𝓝 0) (𝓝 a) := by
      have hs : 0 < r 0 := by simp [h0]
      rw [tendsto_pi_nhds]
      intro j
      have hc : ContinuousAt (fun t => move a i t j) 0 := by
        unfold move
        split_ifs <;> fun_prop
      simpa only [Pi.div_apply,m0,h0,Real.sqrt_one,div_one] using!
        hc.tendsto.div hr.continuousAt.sqrt.tendsto (Real.sqrt_pos_of_pos hs).ne'
    filter_upwards [continuousAt_const.eventually_lt hr.continuousAt
      (show 0 < r 0 by rw [h0]; norm_num),hn.eventually hm] with t ht ht'
    have hs : ∑ j, move a i t j ^ 2 = r t := by rw [move_pow,ha]
    obtain ⟨h1,h2⟩ := unit_normalize (p:=p) _ ht hs
    rw [← h2,m0,h0]
    simpa [normalized, objective] using ht' h1
  have hd := ((move_deriv a i hp).fun_div
    (hr.rpow_const (p:=p/2) (Or.inl (by simp [h0]))) (by simp [h0])).add
    ((hf.fun_div (hr.fun_pow 2) (by simp [h0])).const_mul (eta p))
  have he := hx.hasDerivAt_eq_zero hd
  simp only [m0,h0,Real.one_rpow,one_pow,mul_one,div_one,Nat.cast_ofNat,
    Nat.reduceSub] at he
  linarith

theorem stationarity (hp : 2 < p) (a : Fin n → ℝ) (ha : Maximal p a) (i : Fin n) :
    p * mixed p a i + 4*eta p*a i^3 =
      a i * (p*moment a p + 4*eta p*fourth a) := by
  exact stationarity_near hp a ha.1 (Eventually.of_forall ha.2) i

end EK
