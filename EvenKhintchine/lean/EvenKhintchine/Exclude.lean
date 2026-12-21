import EvenKhintchine.Maximum
noncomputable section
namespace EK
open Finset Filter Topology
variable {n : ℕ} {p : ℝ}

def bench (p : ℝ) := (2:ℝ) ^ (p/2 - 1)

private lemma lattice {x : ℝ} (hp : 2 < p) (h : x^2 = 0 ∨ x^2 = 2) :
    |x| ^ p = x^2 * bench p := by
  rw [show |x|^p = (x^2)^(p/2) by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    push_cast
    rw [show 2*(p/2)=p by ring]]
  rcases h with h|h
  · rw [h,Real.zero_rpow (by linarith),zero_mul]
  · rw [h,bench,Real.rpow_sub (by norm_num),Real.rpow_one]; ring

theorem test_lower (hn : 2 ≤ n) (hp : 2 < p) (a : Fin n → ℝ) (ha : Maximal p a) :
    bench p ≤ objective p a := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let c := Real.sqrt (1/2)
  have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  let v := fun k : Fin n => (if k = i then c else 0) + (if k = j then c else 0)
  have hv (k) : v k ^ 2 = (if k = i then c^2 else 0) + (if k = j then c^2 else 0) := by
    by_cases hi : k = i
    · simp [v,hi,hij]
    · by_cases hj : k = j <;> simp [v,hi,hj,Ne.symm hij]
  have hu : ∑ k, v k ^ 2 = 1 := by
    simp_rw [hv]
    simp [sum_add_distrib,hc]
    norm_num
  have hl (b) : value v b ^ 2 = 0 ∨ value v b ^ 2 = 2 := by
    have he : value v b = c*sign (b i)+c*sign (b j) := by
      simp [value,v,add_mul,ite_mul,sum_add_distrib]
    rw [he]
    cases hb : b i <;> cases hj : b j <;> simp [sign]
      <;> right <;> linarith
  have hm : moment v p = bench p := by
    have h2 := (second v).trans hu
    unfold moment at *
    simp only [Real.rpow_two,sq_abs] at h2
    simp_rw [fun b => lattice hp (hl b), ← sum_mul]
    rw [mul_div_right_comm,h2,one_mul]
  have het : 0 ≤ eta p := by unfold eta; linarith
  have hw : 0 ≤ fourth v := sum_nonneg (fun _ _ => by positivity)
  apply le_trans _ (ha.2 v hu)
  unfold objective
  rw [hm]
  exact le_add_of_nonneg_right (mul_nonneg het hw)

/-- A scalar envelope of the symmetrized derivative, centered at the
second moment of the omitted sum. -/
def Envelope (p : ℝ) : Prop :=
  ∀ b : ℝ, b ≠ 0 → b^2 ≤ 1 → (b^2)⁻¹ < 7/4 → ∃ m : ℝ, ∀ y : ℝ,
    b * (derivPower p (y+b) - derivPower p (y-b)) / 2 ≤
      b^2 * (bench p - 3 * eta p) + m * (y^2-(1-b^2))

theorem mixed_bound (h : Envelope p) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1)
    (i : Fin n) (hb : a i ≠ 0) (hs : (a i^2)⁻¹ < 7/4) :
    a i * mixed p a i ≤ a i^2 * (bench p - 3*eta p) := by
  have hi : a i ^ 2 ≤ 1 :=
    (single_le_sum (f:= fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq ha
  obtain ⟨m,hm⟩ := h _ hb hi hs
  let c := move a i (-a i)
  let e := flip (fun j => i = j)
  let f := fun (b : Fin n → Bool) => sign (b i) * derivPower p (value a b)
  have hv (b) : value a b = value c b + a i * sign (b i) := by
    unfold c
    rw [move_value]
    ring
  have he (b : Fin n → Bool) : value c (e b) = value c b := by
    apply sum_congr rfl
    intro k _
    by_cases ht : i = k
    · subst k; simp [c, move]
    · simp [e,flip,ht]
  have hh (b : Fin n → Bool) :
      a i * (f b + f (e b)) / 2 ≤
      a i^2 * (bench p - 3 * eta p) + m * (value c b ^ 2 - (1-a i^2)) := by
    apply le_trans _ (hm (value c b))
    unfold f
    rw [hv b, hv (e b), he]
    cases hb' : b i <;> simp [e,flip,sign,hb',sub_eq_add_neg,add_comm]
  have hx := sum_le_sum (s:=univ) (fun b _ => hh b)
  have h2 := second c
  have hc : ∑ k, c k ^ 2 = 1 - a i ^ 2 := by simp [c,move_pow,ha]
  unfold moment at h2
  simp only [Real.rpow_two,sq_abs,hc,div_eq_iff (show (2:ℝ)^n ≠ 0 by positivity)] at h2
  rw [← sum_div, ← mul_sum, sum_add_distrib, Equiv.sum_comp, sum_add_distrib, ← mul_sum _ _ m,
    sum_sub_distrib,h2] at hx
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
  change a i * ((∑ b, f b) / 2^n) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hx]

theorem stationary_cutoff (hp : 2 < p) (hq : p < 3) (h : Envelope p)
    (a : Fin n → ℝ) (ha : ∑ i,a i^2 = 1) (ht : bench p ≤ objective p a)
    (hm : ∀ᶠ b in 𝓝 a, ∑ j, b j^2 = 1 → objective p b ≤ objective p a)
    (i : Fin n) (hb : a i ≠ 0) : 7/4 ≤ (a i^2)⁻¹ := by
  by_contra! hs
  have he := mixed_bound h a ha i hb hs
  unfold objective at ht
  have eq := congrArg (fun x : ℝ => a i*x) (stationarity_near hp a ha hm i)
  have he' : 0 < eta p := by unfold eta; linarith
  have hi : a i ^ 2 ≤ 1 :=
    (single_le_sum (f:= fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq ha
  have hw : 0 ≤ fourth a := sum_nonneg (fun _ _ => by positivity)
  have h3 : 0 < p := by linarith
  have h4 := sq_pos_of_ne_zero hb
  -- Use the slightly stronger test with the fourth moment moved to the left.
  have haux : moment a p + 4 * eta p * fourth a / p ≥ bench p := by
    have htest : bench p ≤ moment a p + eta p * fourth a := ht
    have hpp : p ≤ 4 := by linarith
    rw [ge_iff_le, ← sub_le_iff_le_add', le_div_iff₀ h3]
    nlinarith only [mul_le_mul_of_nonneg_right (show bench p - moment a p ≤ eta p * fourth a
      by linarith) h3.le, mul_le_mul_of_nonneg_right hpp (mul_nonneg he'.le hw)]
  have hu := mul_le_mul_of_nonneg_left he h3.le
  rw [ge_iff_le, ← sub_le_iff_le_add', le_div_iff₀ h3] at haux
  linarith only [hu,eq,mul_le_mul_of_nonneg_left haux h4.le,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ eta p * a i^2 by positivity),
    mul_lt_mul_of_pos_right hp (show 0 < eta p * a i^2 by positivity),
    show 0 < eta p * a i^2 by positivity]
theorem good_max (hn : 2 ≤ n) (hp : 2 < p) (hq : p < 3) (h : Envelope p)
    (a : Fin n → ℝ) (ha : Maximal p a) : Good a := by
  intro i
  unfold loc
  split_ifs with hb
  · have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hit := stationary_cutoff hp hq h a ha.1 (test_lower hn hp a ha)
    (Filter.Eventually.of_forall ha.2) i hb
  linarith
end EK
