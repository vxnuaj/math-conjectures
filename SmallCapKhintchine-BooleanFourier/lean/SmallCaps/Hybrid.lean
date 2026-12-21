import SmallCaps.AbsLimit

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology

def hybrid (m n : ℕ) (b r : ℝ) : Vec (m+n) :=
  Fin.append (fun _ => b) (fun _ => r / √(n:ℝ))

theorem split_cube {m n : ℕ} (f : Cube (m+n) → ℝ) :
    E f = E (fun x : Cube m => E fun y : Cube n => f (Fin.append x y)) := by
  unfold E
  rw [← Equiv.sum_comp (Fin.appendEquiv m n) f, Fintype.sum_prod_type, ← sum_div, pow_add,
    mul_comm ((2:ℝ)^m), div_mul_eq_div_div]
  rfl

theorem hybrid_lin {m n : ℕ} (b r : ℝ) (x : Cube m) (y : Cube n) :
    lin (hybrid m n b r) (Fin.append x y) = b * walk x + r * Y n y := by
  rw [lin,Fin.sum_univ_add]
  simp only [hybrid, X, Fin.append_left,Fin.append_right,walk,Y,← mul_sum]
  ring

theorem hybrid_limit (m : ℕ) (b r : ℝ) :
    Tendsto (fun n => moment (hybrid m n b r)) atTop
      (𝓝 (E (fun x : Cube m => gaussian (fun z => |b*walk x + r*z|)))) := by
  have h : ∀ n, moment (hybrid m n b r) =
      E (fun x : Cube m => E (fun y : Cube n => |b * walk x + r * Y n y|)) := by
    intro n
    rw [moment,split_cube]
    simp only [hybrid_lin]
  simp_rw [h]
  unfold E
  exact (tendsto_finsetSum univ (fun x _ => clt_abs (b*walk x) r)).div_const _

theorem hybrid_feasible {m : ℕ} {b : ℝ} (hb : 0 < b) (hm : m*b^2 < 1) :
    ∀ᶠ n : ℕ in atTop, unitCap (hybrid m n b (√(1-m*b^2))) b := by
  let r := √(1-m*b^2)
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop r
  filter_upwards [eventually_gt_atTop (0:ℕ), (tendsto_order.mp h).2 _ hb] with n hn hle
  have hn' : 0 < (n:ℝ) := by positivity
  constructor
  · rw [normSq,Fin.sum_univ_add]
    simp only [hybrid, Fin.append_left, Fin.append_right, sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,div_pow,sq_sqrt (sub_pos.mpr hm).le,sq_sqrt hn'.le]
    field_simp
    ring
  · intro i
    induction i using Fin.addCases with
    | left i => simp [hybrid, abs_of_pos hb]
    | right i =>
      rw [hybrid, Fin.append_right,abs_of_nonneg (by positivity)]
      exact hle.le

theorem sym_coeff {n : ℕ} {a : Vec n} {i j : Fin n} (he : a i = a j) :
    coeff (fun x => sg (lin a x)) i = coeff (fun x => sg (lin a x)) j := by
  let e := Equiv.swap i j
  let p := e.arrowCongr (Equiv.refl Bool)
  have ha : ∀ k, a (e k) = a k := by
    intro k
    by_cases h : k = i
    · subst k; simpa [e] using he.symm
    by_cases g : k = j
    · subst k; simpa [e] using he
    exact congrArg a (Equiv.swap_apply_of_ne_of_ne h g)
  have hx : ∀ x : Cube n, ∀ k, X (p x) (e k) = X x k := by
    intro x k
    change (if x (e.symm (e k)) then (1:ℝ) else -1) = _
    rw [e.symm_apply_apply]; rfl
  have hlin : ∀ x : Cube n, lin a (p x) = lin a x := by
    intro x
    rw [lin, ← Equiv.sum_comp e]
    simp only [ha,hx,lin]
  have hij : e i = j := Equiv.swap_apply_left i j
  unfold coeff E
  congr 1
  apply Fintype.sum_equiv p
  intro x
  dsimp only
  rw [hlin,← hij,hx]

def threshold (m n : ℕ) (t : ℝ) (x : Cube (m+n)) := sg (lin (hybrid m n t 1) x)
def active (m n : ℕ) (t : ℝ) :=
  ∑ i : Fin m, coeff (threshold m n t) (Fin.castAdd n i)
def residual (m n : ℕ) (t : ℝ) :=
  ∑ i : Fin n, 1 / √(n:ℝ) * coeff (threshold m n t) (Fin.natAdd m i)

theorem threshold_bool (m n : ℕ) (t : ℝ) : boolean (threshold m n t) := by
  intro x
  unfold threshold sg; split <;> simp

theorem threshold_test (m n : ℕ) (t z : ℝ) :
    E (fun x => threshold m n t x * lin (hybrid m n z 1) x) =
      z * active m n t + residual m n t := by
  rw [support_identity,Fin.sum_univ_add]
  simp only [hybrid,Fin.append_left,Fin.append_right,active,residual,mul_sum]

theorem threshold_exact (m n : ℕ) (t : ℝ) :
    moment (hybrid m n t 1) = t * active m n t + residual m n t := by
  rw [← threshold_test]
  simp only [moment,threshold,sg_mul]

theorem active_eq {m : ℕ} (hm : 0 < m) (n : ℕ) (t : ℝ) (i : Fin m) :
    coeff (threshold m n t) (Fin.castAdd n i) = active m n t / m := by
  rw [eq_div_iff (by positivity : (m:ℝ) ≠ 0),active]
  have he : ∀ j : Fin m, coeff (threshold m n t) (Fin.castAdd n j) =
      coeff (threshold m n t) (Fin.castAdd n i) :=
    fun _ => sym_coeff (a := hybrid m n t 1) (by simp [hybrid])
  rw [sum_congr rfl (fun j _ => he j), sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem residual_eq {n : ℕ} (hn : 0 < n) (m : ℕ) (t : ℝ) (i : Fin n) :
    coeff (threshold m n t) (Fin.natAdd m i) = residual m n t / √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [eq_div_iff (by positivity : √(n:ℝ) ≠ 0),residual]
  have he : ∀ j : Fin n, coeff (threshold m n t) (Fin.natAdd m j) =
      coeff (threshold m n t) (Fin.natAdd m i) :=
    fun _ => sym_coeff (a := hybrid m n t 1) (by simp [hybrid])
  rw [← mul_sum, sum_congr rfl (fun j _ => he j),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  rw [sq_sqrt hp.le]

theorem threshold_weight {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    W (threshold m n t) = m * (active m n t / m)^2 + residual m n t ^ 2 := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [W,normSq, Fin.sum_univ_add]
  simp only [active_eq hm,residual_eq hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_pow,sq_sqrt hp.le]
  field_simp

end SmallCaps
