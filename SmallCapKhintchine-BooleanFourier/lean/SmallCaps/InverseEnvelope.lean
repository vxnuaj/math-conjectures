import SmallCaps.InverseProduct

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def env (D x : ℝ) := exp (-(x^2/D))
def bump (x : ℝ) := 1/(1+x^2)
def shape (x : ℝ) := (24*x^6+x^4)*env 4 x

theorem env_pos (D x : ℝ) : 0 < env D x := exp_pos _
theorem bump_pos (x : ℝ) : 0 < bump x := by unfold bump; positivity
theorem bump_le (x : ℝ) : bump x ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith only [sq_nonneg x])

theorem env_bound (ha : 0 < a) (x : ℝ) (hk : 0 < k) :
    x^(2*k)*env a x ≤ (a*k)^k := by
  have he : x^2 ≤ a*k*exp (x^2/(a*k)) := by
    have hm := add_one_le_exp (x^2/(a*k))
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    linarith only [hm]
  have hh := pow_le_pow_left₀ (sq_nonneg _) he k
  rw [mul_pow,← exp_nat_mul,show (k:ℝ)*(x^2/(a*k))=x^2/a by field_simp] at hh
  rw [pow_mul,env,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact hh

theorem env_bump (ha : 0 < a) (x : ℝ) : env a x ≤ (1+a)*bump x := by
  unfold bump
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have he := env_bound ha x (by decide : 0 < 1)
  norm_num at he
  linarith only [he,show env a x ≤ 1 from exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))]

theorem shape_bounds (x : ℝ) :
    shape x ≤ 100000*x^2*bump x ∧ shape x ≤ 2000000*bump x := by
  have h1 := env_bound (by norm_num : (0:ℝ) < 4) x (by decide : 0 < 1)
  have h2 := env_bound (by norm_num : (0:ℝ) < 4) x (by decide : 0 < 2)
  have h3 := env_bound (by norm_num : (0:ℝ) < 4) x (by decide : 0 < 3)
  have h4 := env_bound (by norm_num : (0:ℝ) < 4) x (by decide : 0 < 4)
  norm_num at h1 h2 h3 h4
  unfold shape bump
  constructor <;> rw [mul_one_div,le_div_iff₀ (by positivity)]
  · have hh : (24*x^6+25*x^4+x^2)*env 4 x ≤ 100000 := by linarith only [h1,h2,h3]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]
  linarith only [h2,h3,h4]

def surrogate (v t B : ℝ) := exp (-((t/B)^2/2+v*(t/B)^4/12))

theorem Row.surrogate_bound (H : Row d B) (ht : |t| ≤ 1/2)
    (hv : 0 ≤ v) (hl : v ≤ B^4*fourth d)
    (hu : B^4*fourth d-v ≤ 4*s) (hs : B^3 ≤ s) :
    |cubeCos d t - surrogate v t B| ≤ s*shape (t/B) := by
  let y := -((t/B)^2/2+v*(t/B)^4/12)
  let x := (B^4*fourth d-v)*(t/B)^4/12
  have hp := H.pos
  have hx : 0 ≤ x := by unfold x; have := sub_nonneg.mpr hl; positivity
  have he : y-x = -(normSq d*t^2/2+fourth d*t^4/12) := by
    unfold x y
    rw [H.mass]
    field_simp
    ring
  have h1 : exp y ≤ env 4 (t/B) :=
    exp_le_exp.mpr (by unfold y; linarith only [sq_nonneg (t/B),
      show 0 ≤ v*(t/B)^4 by positivity])
  have h2 : x ≤ s*(t/B)^4 := by
    unfold x
    have := show 0 ≤ s from (by positivity : 0 ≤ B^3).trans hs
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (t/B)^4 by positivity),
      show 0 ≤ s*(t/B)^4 by positivity]
  have h3 : |exp (y-x) - exp y| ≤ s*(t/B)^4*env 4 (t/B) := by
    rw [abs_sub_comm,abs_of_nonneg (exp_gap hx).1]
    exact (exp_gap hx).2.trans (mul_le_mul h2 h1 (exp_pos _).le (hx.trans h2))
  change |cubeCos d t - exp y| ≤ _
  apply (abs_sub_le _ (exp (y-x)) _).trans
  rw [he] at h3 ⊢
  have hh := H.sixth ht
  change _ ≤ 24*B^3*(t/B)^6*env 4 (t/B) at hh
  unfold shape
  linarith only [h3,hh,mul_le_mul_of_nonneg_right hs (mul_nonneg
    (by positivity : 0 ≤ (t/B)^6) (env_pos 4 (t/B)).le)]


theorem Row.transport (H : Row d B) (ht : |t| ≤ 1/2) :
    |cubeCos d t - surrogate (B^2) t B| ≤ B^3*shape (t/B) := by
  have hp := H.pos
  have he := congrArg (B^2*·) H.unit
  apply H.surrogate_bound ht (sq_nonneg _) _ _ le_rfl
  · linarith only [he,mul_le_mul_of_nonneg_left H.low (show 0 ≤ B^4 by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left H.high (show 0 ≤ B^4 by positivity),
    mul_le_mul_of_nonneg_left H.one (pow_nonneg hp.le 3)]

theorem Row.compare {g : Vec k} (H : Row d B) (G : Row g B) (ht : |t| ≤ 1/2) :
    |cubeCos d t - cubeCos g t| ≤ 200000*B*t^2*bump (t/B) := by
  have hp := H.pos
  apply (abs_sub_le _ (surrogate (B^2) t B) _).trans
  rw [abs_sub_comm (surrogate _ _ _)]
  apply (add_le_add (H.transport ht) (G.transport ht)).trans
  have he := mul_le_mul_of_nonneg_left (shape_bounds (t/B)).1 (pow_nonneg hp.le 3)
  field_simp at he
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem Row.normal (H : Row d B) (ht : |t| ≤ 1/2) :
    |cubeCos d t - env 2 (t/B)| ≤ 2000000*B^2*bump (t/B) := by
  have hp := H.pos
  have he : env 2 (t/B) = surrogate 0 t B := by simp [env,surrogate]
  rw [he]
  apply le_trans (H.surrogate_bound ht le_rfl _ _ (s := B^2) _)
  · linarith only [mul_le_mul_of_nonneg_left (shape_bounds (t/B)).2 (sq_nonneg B)]
  · exact mul_nonneg (by positivity) ((zero_le_one.trans H.size).trans H.low)
  · linarith only [mul_le_mul_of_nonneg_left H.four (sq_nonneg B),sq_nonneg B]
  linarith only [mul_le_mul_of_nonneg_left H.one (sq_nonneg B)]

end SmallCaps.QI

