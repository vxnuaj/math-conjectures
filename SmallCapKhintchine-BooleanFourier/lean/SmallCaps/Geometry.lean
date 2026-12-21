import SmallCaps.Slices
import SmallCaps.Window

noncomputable section
namespace SmallCaps
open Real Finset
variable {m n k : ℕ} {s : Finset (Fin n)} {a : Vec n} {h : ℝ}

def remainder (a : Vec n) (s : Finset (Fin n)) (h : ℝ) (i : Fin n) :=
  |a i| - if i ∈ s then h else 0

structure Near (a : Vec n) (s : Finset (Fin n)) (h : ℝ) : Prop where
  odd : Odd s.card
  pos : 0 < h
  mean : mass s a = s.card * h
  small : 200 * normSq (remainder a s h) ≤ h^2

def Rigidity : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → ∀ {n : ℕ} (a : Vec n), normSq a = 1 →
    cap a (u m / M (m+2)) → M (m+2) ≤ moment a →
    ∃ s : Finset (Fin n), ∃ h : ℝ, Near a s h

def reflect (a : Vec n) : Equiv.Perm (Cube n) where
  toFun x i := if 0 ≤ a i then x i else !(x i)
  invFun x i := if 0 ≤ a i then x i else !(x i)
  left_inv x := by funext i; by_cases h : 0 ≤ a i <;> simp [h]
  right_inv x := by funext i; by_cases h : 0 ≤ a i <;> simp [h]

theorem X_reflect (a : Vec n) (i : Fin n) (x : Cube n) :
    X (reflect a x) i = sg (a i) * X x i := by
  by_cases h : 0 ≤ a i <;> cases hx : x i <;> simp [X,sg,reflect,h,hx]

theorem block_reflect (a : Vec n) (s : Finset (Fin n)) (x : Cube n) :
    block s a (reflect a x) = plain s x := by
  apply sum_congr rfl
  intro i _
  rw [X_reflect,← mul_assoc, ← sq, show sg (a i)^2 = 1 by unfold sg; split <;> norm_num,one_mul]

theorem residual_lin (a : Vec n) (s : Finset (Fin n)) (h : ℝ) (x : Cube n) :
    lin a (reflect a x) - h*plain s x = lin (remainder a s h) x := by
  unfold lin plain
  simp only [remainder, X_reflect, ← mul_assoc, mul_comm (a _) (sg _), sg_mul,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_mem,univ_inter,mul_sum]

theorem block_residual_mean (e : mass s a = s.card*h) : ∑ i ∈ s, remainder a s h i = 0 := by
  unfold mass at e
  simp only [remainder,sum_sub_distrib,sum_ite_mem,inter_self,sum_const,nsmul_eq_mul,e,sub_self]

theorem residual_mean (hn : Near a s h) : ∑ i ∈ s, remainder a s h i = 0 :=
  block_residual_mean hn.mean

theorem residual_energy (ha : normSq a = 1) (hn : Near a s h) :
    normSq (remainder a s h) + s.card*h^2 = 1 := by
  have e := hn.mean
  unfold mass at e
  unfold normSq at ha ⊢
  simp only [remainder,sub_sq,sq_abs,mul_ite,mul_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_add_distrib,sum_sub_distrib,sum_ite_mem,univ_inter,ha,
    sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,e]
  ring

theorem inverse_plain (ho : Odd s.card) :
    E (fun x => 1 / |plain s x|^3) ≤ 17/8*u s.card := by
  have he : ∀ x, plain s x = block s (fun _ => 1) x := fun _ => by simp [plain,block,sg]
  simp_rw [he]
  rw [block_law s _ (fun z => 1/|z|^3),← walk_law]
  exact walk_inverse ho

theorem average_cost (ho : Odd s.card) (hp : 0 < h) (hm : mass s a = s.card*h) :
    E (fun x => cost h (block s a x) (lin a x)) ≤
      (1377/32) / h^3 * normSq (remainder a s h)^2 * u s.card := by
  let d := remainder a s h
  have he : E (fun x => cost h (block s a x) (lin a x)) =
      (27/16)/h^3 * E (fun x => (1/|plain s x|^3)*(lin d x)^4) := by
    rw [← E_mul,E,← Equiv.sum_comp (reflect a),E]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [cost,block_reflect,residual_lin,Even.pow_abs (show Even 4 by decide)]
    unfold d
    rw [mul_pow]
    ring
  rw [he]
  have h1 := fourth_weighted s ho.pos d (block_residual_mean hm) (fun z => 1/|z|^3)
    (fun _ => by positivity)
  have h2 := mul_le_mul_of_nonneg_left (inverse_plain ho) (show 0 ≤ 12*normSq d^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ (27/16)/h^3 by positivity)
  unfold d at h3 ⊢
  exact h3.trans_eq (by ring)

theorem block_estimate {f : Cube n → ℝ} (ho : Odd s.card) (hp : 0 < h)
    (hm : mass s a = s.card*h) (hf : bounded f) :
    E (fun x => f x*lin a x) + h/2 * E (fun x => |f x-sg (block s a x)|) ≤
      mass s a * u s.card + (1377/32)/h^3 * normSq (remainder a s h)^2 * u s.card := by
  have hh := local_stability (S := lin a) hp (block_gap ho a) hf
  rw [block_correlation a rfl ho] at hh
  exact hh.trans (add_le_add_right (average_cost ho hp hm) _)

theorem cost_bound (hn : Near a s h) :
    E (fun x => cost h (block s a x) (lin a x)) ≤
      (1377/32) / h^3 * normSq (remainder a s h)^2 * u s.card :=
  average_cost hn.odd hn.pos hn.mean

theorem near_test_scalar {K h e : ℝ} (hk : 1 ≤ K) (hh : 0 < h) (he : 0 ≤ e)
    (heq : e + K*h^2 = 1) (hsmall : 200*e ≤ h^2) :
    (1377/32)/h^3 * e^2 ≤ (√K - K*h)/2 := by
  have hk' : 0 < K := by linarith
  have hs := sq_sqrt hk'.le
  have hp := sqrt_pos_of_pos hk'
  have hr : √K*h ≤ 1 := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ √K*h) zero_le_one).mp
    rw [mul_pow,hs]; linarith
  have hl : 4 ≤ 5*√K*h := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ 5*√K*h)).mp
    rw [mul_pow,mul_pow,hs]
    linarith only [hsmall,heq,mul_le_mul_of_nonneg_right hk (sq_nonneg h)]
  have hd : 0 ≤ √K - K*h := by
    nlinarith only [mul_le_mul_of_nonneg_left hr hp.le,congrArg (fun x => x*h) hs]
  have he' : e ≤ 9/4*h*(√K-K*h) := by
    have hy := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    have hy' : (√K)^2 * h^2 = K*h^2 := by rw [hs]
    linarith only [heq,hy,hy',sq_nonneg (1-√K*h)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hsmall he, mul_le_mul_of_nonneg_right he' (sq_nonneg h),
    mul_nonneg hd (pow_nonneg hh.le 3)]

theorem near_test (ha : normSq a = 1) (hn : Near a s h) : Test a s s.card h := by
  have he : 0 ≤ normSq (remainder a s h) := by unfold normSq; positivity
  have h1 := near_test_scalar (by exact_mod_cast hn.odd.pos : 1 ≤ (s.card:ℝ))
    hn.pos he (residual_energy ha hn) hn.small
  refine ⟨rfl,hn.odd,hn.pos,(cost_bound hn).trans ?_⟩
  rw [M,hn.mean]
  linarith only [mul_le_mul_of_nonneg_right h1 (u_pos hn.odd.pos).le]

theorem near_size (ho : Odd m) (ha : normSq a = 1) (hc : cap a (u m / M (m+2)))
    (hn : Near a s h) : s.card = m ∨ m+2 ≤ s.card := by
  have hs := hn.odd
  by_contra! hno
  have hk : s.card + 2 ≤ m := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := ho
    omega
  have hk' : (s.card:ℝ)+2 ≤ m := by exact_mod_cast hk
  have hkp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.pos
  have hcap := active_cap s hc
  rw [← show mass s a = ∑ i ∈ s, |a i| by rfl,hn.mean] at hcap
  have hb := (le_div_iff₀ (M_pos (show 0 < m+2 by omega))).mp (le_of_mul_le_mul_left hcap hkp)
  have hsq := (sq_le_sq₀ (mul_pos hn.pos (M_pos (by omega : 0 < m+2))).le
    (u_pos ho.pos).le).mpr hb
  rw [mul_pow] at hsq
  have hsmall := hn.small
  have he := residual_energy ha hn
  have h1 : 1 ≤ (s.card+1:ℝ)*h^2 := by linarith only [hsmall,he,sq_nonneg h]
  have hv : V (m+2) ≤ (m-1:ℝ)*u m^2 := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (M (m+2))),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ (s.card:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hk' (sq_nonneg (u m))]
  have hv' := V_step ho
  rw [V_formula m] at hv'
  have hu : 0 < u m^2 := sq_pos_of_pos (u_pos ho.pos)
  linarith only [hv',mul_le_mul_of_nonneg_right hv (sq_nonneg ((m:ℝ)+1)),
    mul_pos (show 0 < (m:ℝ)^2 + m + 1 by positivity) hu]

theorem locate_of_rigidity (hr : Rigidity) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m → Locate m := by
  obtain ⟨m₀,hr⟩ := hr
  refine ⟨m₀,fun m hm ho => ?_⟩
  intro n a ha hc hv
  obtain ⟨s,h,hn⟩ := hr m hm ho a ha hc hv
  exact ⟨s,s.card,h,near_test ha hn,near_size ho ha hc hn⟩

theorem finite_stability {f : Cube n → ℝ}
    (ha : normSq a = 1) (hn : Near a s h) (hf : bounded f) :
    E (fun x => f x * lin a x) + h/2 * E (fun x => |f x - sg (block s a x)|) ≤
      (M s.card + mass s a * u s.card)/2 ∧
    (M s.card + mass s a * u s.card)/2 ≤
      M s.card - M s.card/4 * normSq (remainder a s h) := by
  constructor
  · linarith only [tested (near_test ha hn) hf]
  have hs : 0 ≤ (s.card:ℝ) := by positivity
  have he := residual_energy ha hn
  have h1 : 2 * (√(s.card:ℝ)*h) ≤ 2 - normSq (remainder a s h) := by
    have hu := sq_nonneg (1-√(s.card:ℝ)*h)
    rw [sub_sq,mul_pow,sq_sqrt hs] at hu
    linarith only [he,hu]
  have heq : mass s a * u s.card = M s.card * (√(s.card:ℝ) * h) := by
    rw [hn.mean,M]
    linear_combination - u s.card * h * sq_sqrt hs
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left h1 (M_pos hn.odd.pos).le]

end SmallCaps
