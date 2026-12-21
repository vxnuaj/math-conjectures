import EvenKhintchine.Lift

/-! Rigidity for mixtures at a scalar extremum with equal nonzero magnitudes. -/
noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition
variable {n m : ℕ} {p c : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin m)}

def EqualSupport (a : Fin n → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i, a i ^ 2 = 0 ∨ a i ^ 2 = c

theorem support_flat {a : Fin n → ℝ} (hn : 2 ≤ n) (h : IsFlat a) : EqualSupport a := by
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  refine ⟨1/n,by positivity,by rw [div_lt_iff₀ (by positivity),one_mul];exact h1,fun i => .inr ?_⟩
  rw [← sq_abs,h i,div_pow,one_pow,sq_sqrt (by positivity)]

theorem support_pad {a : Fin (n+1) → ℝ} (hn : 2 ≤ n) (h : IsPad a) : EqualSupport a := by
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨j,hj⟩ := h
  refine ⟨1/n,by positivity,by rw [div_lt_iff₀ (by positivity),one_mul];exact h1,fun i => ?_⟩
  rw [← sq_abs,hj i,pad]
  split
  · left;norm_num
  · right;rw [div_pow,one_pow,sq_sqrt (by positivity)]

theorem support_pair {a : Fin n → ℝ} (h : IsPair a) : EqualSupport a :=
  ⟨1/2,by norm_num,by norm_num,h⟩

theorem support_rigidity {a b : Fin n → ℝ} (ha : energy a = 1) (hb : energy b = 1)
    (hf : EqualSupport a) (h : ∀ s, value a s^2 = value b s^2) : angleLoss a b = 0 := by
  obtain ⟨c,hc,hc',he⟩ := hf
  let d (i : Fin n) := if a i = 0 then 0 else b i
  have hd : pairing a d = pairing a b := by
    unfold pairing
    apply sum_congr rfl
    intro i _
    by_cases hi : a i = 0 <;> simp [d,hi]
  have ht : (∑ i, a i^2*b i^2) = c * energy d := by
    rw [energy,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases he i with hi|hi
    · simp [d,sq_eq_zero_iff.mp hi]
    · simp [d,show a i ≠ 0 by intro hh;rw [hh] at hi; nlinarith,hi]
  have he' : (∑ i, a i^4) = c := by
    calc
      _ = c * energy a := by
        rw [energy,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show a i^4 = (a i^2)^2 by ring]
        rcases he i with hi|hi <;> rw [hi] <;> ring
      _ = c := by rw [ha,mul_one]
  have hh : avg (fun s => value a s ^ 2 * value b s ^ 2) =
      avg (fun s => value a s ^ 4) := avg_congr (fun s => by rw [← h s];ring)
  rw [mixed_fourth,avg_fourth,ha,hb,ht,he'] at hh
  have hd' := (Cube.mixed_bound a d).2
  rw [ha,one_mul,hd] at hd'
  have hl := angle_nn ha hb
  apply le_antisymm _ hl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc')
  unfold angleLoss
  linarith only [hh,mul_le_mul_of_nonneg_left hd' hc.le]

private theorem mean_zero (M : Mixture n (Fin m)) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    (he : M.mean f = 0) (i : Fin m) (hi : M.w i ≠ 0) : f i = 0 :=
  (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (M.nn j) (hf j))).mp he i (mem_univ _))).resolve_left hi

theorem Rel.rigidity (h : Rel v M) (hv : unit v) (hvar : M.variance = 0)
    (hf : ∀ i, M.w i ≠ 0 → EqualSupport (M.a i)) : OnLine v := by
  have he (i) (hi : M.w i ≠ 0) (s) : value (M.a i) s^2 = M.z s := by
    have h1 := mean_zero M (f:=fun j => avg fun b => M.dev j b ^ 2)
      (fun j => avg_nn fun _ => sq_nonneg _) hvar i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (avg_zero (fun _ => sq_nonneg _) h1 s))
  rw [← rank_zero hv,h.rank_eq,Mixture.mean]
  apply sum_eq_zero
  intro i _
  by_cases hi : M.w i = 0
  · rw [hi,zero_mul]
  rw [Mixture.mean]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : M.w j = 0
  · rw [hj,zero_mul]
  rw [support_rigidity (M.unit i) (M.unit j) (hf i hi)
    (fun s => (he i hi s).trans (he j hj s).symm),mul_zero]

theorem Rel.strict (h : Rel v M) (hv : unit v) {A L d : ℝ} (hd : 0 < d)
    {f : (Fin n → ℝ) → ℝ} (hb : A + d * M.variance ≤ M.mean (fun j => f (M.a j)))
    (hf : ∀ a, energy a = 1 → f a ≤ L)
    (he : ∀ a, energy a = 1 → f a = L → EqualSupport a) :
    A ≤ L ∧ (A = L → OnLine v) := by
  have hh := M.mean_mono (fun j => hf _ (M.unit j))
  rw [M.mean_const] at hh
  refine ⟨by linarith only [hb,hh,mul_nonneg hd.le M.var_nn],fun hA => ?_⟩
  have hz : M.variance = 0 := by
    apply le_antisymm _ M.var_nn
    apply le_of_mul_le_mul_left _ hd
    linarith only [hb,hA,hh]
  apply h.rigidity hv hz
  have he' : M.mean (fun i => L-f (M.a i)) = 0 := by
    rw [M.mean_sub,M.mean_const]
    rw [hz] at hb
    linarith
  intro i hi
  exact he _ (M.unit i) (sub_eq_zero.mp (mean_zero M
    (fun j => sub_nonneg.mpr (hf _ (M.unit j))) he' i hi)).symm

end EK.Hilbert
