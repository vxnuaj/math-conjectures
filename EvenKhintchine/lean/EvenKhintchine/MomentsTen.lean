import EvenKhintchine.FiveMajorant

/-! Elementary symmetric functions of squared coefficients and moments through order ten. -/
noncomputable section
namespace EK.Five
open Cube Real Finset
variable {n : ℕ}

structure ES where
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ

def ES.add (x : ℝ) (e : ES) : ES :=
  ⟨e.t+x,e.u+x*e.t,e.v+x*e.u,e.w+x*e.v,e.z+x*e.w⟩
def es : {k : ℕ} → (Fin k → ℝ) → ES
  | 0, _ => ⟨0,0,0,0,0⟩
  | _+1, a => ES.add (a 0^2) (es (drop a))

def m4 (e : ES) := e.t^2+4*e.u
def m6 (e : ES) := e.t^3+12*e.t*e.u+48*e.v
def m8 (e : ES) := e.t^4+24*e.t^2*e.u+16*e.u^2+256*e.t*e.v+1088*e.w
def m10 (e : ES) := e.t^5+40*e.t^3*e.u+80*e.t*e.u^2+800*e.t^2*e.v+
  640*e.u*e.v+9280*e.t*e.w+39680*e.z
def pm (a : Fin n → ℝ) (k : ℕ) := avg (fun s => value a s ^ k)

private theorem pm4 (a : Fin (n+1) → ℝ) :
    pm a 4 = pm (drop a) 4 + (6*a 0^2)*pm (drop a) 2 + a 0^4 := by
  unfold pm
  rw [avg_step,← avg_const (n:=n) (a 0^4)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false]
  ring

private theorem pm6 (a : Fin (n+1) → ℝ) :
    pm a 6 = pm (drop a) 6 + (15*a 0^2)*pm (drop a) 4 +
      (15*a 0^4)*pm (drop a) 2 + a 0^6 := by
  unfold pm
  rw [avg_step,← avg_const (n:=n) (a 0^6)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false]
  ring

private theorem pm8 (a : Fin (n+1) → ℝ) :
    pm a 8 = pm (drop a) 8 + (28*a 0^2)*pm (drop a) 6 +
      (70*a 0^4)*pm (drop a) 4 + (28*a 0^6)*pm (drop a) 2 + a 0^8 := by
  unfold pm
  rw [avg_step,← avg_const (n:=n) (a 0^8)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false]
  ring

private theorem pm10 (a : Fin (n+1) → ℝ) :
    pm a 10 = pm (drop a) 10 + (45*a 0^2)*pm (drop a) 8 +
      (210*a 0^4)*pm (drop a) 6 + (210*a 0^6)*pm (drop a) 4 +
      (45*a 0^8)*pm (drop a) 2 + a 0^10 := by
  unfold pm
  rw [avg_step,← avg_const (n:=n) (a 0^10)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem es_t (a : Fin n → ℝ) : (es a).t = energy a := by
  induction n with
  | zero => simp [es,energy]
  | succ n ih => rw [es,ES.add,energy_step,add_comm];simp [ih]

theorem eval_moments (a : Fin n → ℝ) :
    pm a 2 = (es a).t ∧ pm a 4 = m4 (es a) ∧ pm a 6 = m6 (es a) ∧
      pm a 8 = m8 (es a) ∧ pm a 10 = m10 (es a) := by
  induction n with
  | zero => simp [pm,es,m4,m6,m8,m10,value,avg_const]
  | succ n ih =>
    obtain ⟨h2,h4,h6,h8,h10⟩ := ih (drop a)
    refine ⟨(avg_sq a).trans (es_t a).symm,?_⟩
    rw [pm4,pm6,pm8,pm10,h2,h4,h6,h8,h10,es]
    simp only [ES.add,m4,m6,m8,m10]
    exact ⟨by ring,by ring,by ring,by ring⟩

def expected (r t : ℝ) (e : ES) :=
  c1 r t*e.t + c2 r t*m4 e + c3 r t*m6 e + c4 r t*m8 e + c5 r t*m10 e

theorem eval_expected (a : Fin n → ℝ) (r t : ℝ) :
    avg (fun s => value a s ^ 2 * Q r t (value a s ^ 2)) = expected r t (es a) := by
  obtain ⟨h2,h4,h6,h8,h10⟩ := eval_moments a
  rw [expected,← h2,← h4,← h6,← h8,← h10]
  unfold pm
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  unfold Q poly;ring

theorem expected_upper (a : Fin n → ℝ) (ha : ∑ i, |a i| ≤ 2) {p : ℝ} (hp : 2 < p) (hu : p < 4) :
    moment a p ≤ expected (p/2) (2^(p/2)) (es a) := by
  rw [← eval_expected,← avg_pow]
  apply avg_mono
  intro s
  have h1 : |value a s| ≤ 2 := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ ha)
    apply sum_le_sum
    intro i _
    cases h : s i <;> simp [sign]
  rw [show p/2=1+(p/2-1) by ring]
  exact power_upper (by linarith) (by linarith) (sq_nonneg _)
    (by nlinarith [sq_abs (value a s),abs_nonneg (value a s)])

end EK.Five
