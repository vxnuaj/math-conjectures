import SmallCaps.GridProduct

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def wall (k : ℕ) := avg (fun t => cos t^k)
def rise (o : Bool) : ℕ := if o then 1 else 0

theorem tilt_eq (o : Bool) (t : ℝ) : tilt o t = cos t^rise o := by
  cases o <;> simp [tilt,rise]

theorem tilt_abs (o : Bool) (t : ℝ) : |tilt o t| ≤ 1 := by
  rw [tilt_eq,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one t)

theorem law_wall (k : ℕ) : Law (fun t => cos t^k) (wall k) :=
  ⟨intg_of_cont (by fun_prop),rfl⟩

theorem wall_nn (k : ℕ) : 0 ≤ wall k :=
  (constant 0).le (law_wall k) fun _ ht => pow_nonneg (cos_pos ht).le _

theorem wall_dec (h : k ≤ m) : wall m ≤ wall k :=
  (law_wall m).le (law_wall k) fun _ ht =>
    pow_le_pow_of_le_one (cos_pos ht).le (cos_le_one _) h

theorem wall_step (k : ℕ) :
    wall (k+2) = ((k:ℝ)+1)/(k+2)*wall k := by
  rw [wall,avg,integral_cos_pow,cos_pi_div_two,sin_zero,
    zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero,zero_div,zero_add,wall,avg]
  ring

theorem law_second (k : ℕ) :
    Law (fun t => sin t^2*cos t^k) (wall k/((k:ℝ)+2)) := by
  apply ((law_wall k).sub (law_wall (k+2))).congr
  · intro t _
    rw [pow_add,sin_sq]
    ring
  rw [wall_step]
  field_simp
  ring

theorem law_fourth (k : ℕ) :
    Law (fun t => sin t^4*cos t^k) (3*wall k/(((k:ℝ)+2)*(k+4))) := by
  apply ((law_second k).sub (law_second (k+2))).congr
  · intro t _
    rw [pow_add,show sin t ^ 4 = sin t ^ 2 * (1-cos t^2) by rw [← sin_sq]; ring]
    ring
  rw [wall_step]
  push_cast
  rw [show (k:ℝ)+2+2=k+4 by ring]
  field_simp
  ring

theorem even_wall (hk : Even k) : wall k = SmallCaps.u (k+1) := by
  obtain ⟨l,rfl⟩ := hk
  have he := half_period_cos l
  rw [QI.int_even (f := fun t => cos t^(2*l)) (by fun_prop) (by simp)] at he
  rw [← two_mul,wall,avg]
  field_simp
  linarith only [he]

theorem walk_upper (hk : Odd k) : M k ≤ 1 := by
  rcases lt_or_eq_of_le (show 1 ≤ k from hk.pos) with h|h
  · exact (M_strict (by decide : Odd 1) hk h).le.trans (by norm_num [M,u])
  subst k
  norm_num [M,u]

theorem wall_bound (k : ℕ) : √(k:ℝ)*wall k ≤ 1 := by
  rcases Nat.even_or_odd k with he|ho
  · rw [even_wall he]
    have hh : Odd (k+1) := by obtain ⟨j,rfl⟩ := he; exact ⟨j,by omega⟩
    apply le_trans _ (walk_upper hh)
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by norm_num)) (u_pos (by omega)).le
  obtain ⟨j,rfl⟩ := ho
  have hh : Even (2*j) := ⟨j,two_mul _⟩
  apply le_trans (mul_le_mul_of_nonneg_left (wall_dec (Nat.le_succ (2*j))) (sqrt_nonneg _))
  rw [even_wall hh]
  exact walk_upper ⟨j,rfl⟩


theorem flat_wall (hk : QI.parity o k) :
    QI.mAbs k = ((k:ℝ)+rise o)*wall (k+rise o) := by
  cases o
  · have hh : Even k := hk
    simpa only [rise,Bool.false_eq_true,if_false,Nat.add_zero,Nat.cast_zero,add_zero,
      even_wall hh,QI.mAbs] using QI.even_mean hh
  have hh : Odd k := hk
  have he : Even (k+1) := by obtain ⟨j,rfl⟩ := hh; exact ⟨j+1,by omega⟩
  rw [QI.mAbs,walk_mean hh,rise,if_pos rfl,Nat.cast_one,even_wall he]
  linarith only [u_step hh]

theorem flat_transform (hp : QI.parity o k) :
    Law (fun t => (1-tilt o t*cos t^k)/sin t^2) (QI.mAbs k) := by
  have h : phaseParity o (fun _ : Fin k => 1) := by cases o <;> simpa [phaseParity,QI.parity] using hp
  have he : row (fun _ : Fin k => (1:ℤ)) = fun _ => 1 := by ext; simp [row]
  simpa only [he,cubeCos_ones,moment,lin,one_mul,walk,QI.mAbs] using row_magnitude h

def massUnit (k : ℕ) := QI.mAbs k/√(k:ℝ)
def grain (o : Bool) (k : ℕ) := wall (k+rise o)/((k:ℝ)+rise o+2)

theorem grain_law (k : ℕ) (o : Bool) :
    Law (fun t => tilt o t*sin t^2*cos t^k) (grain o k) := by
  apply (law_second (k+rise o)).congr
  · intro t _
    rw [tilt_eq,pow_add]
    ring
  simp [grain]

theorem grain_eq (hk : 0 < k) (hp : QI.parity o k) :
    √(k:ℝ)*grain o k =
      massUnit k * (k/((k:ℝ)+rise o)) * (1/((k:ℝ)+rise o+2)) := by
  have h : 0 < (k:ℝ) := by positivity
  unfold grain massUnit
  rw [flat_wall hp]
  field_simp
  rw [sq_sqrt h.le,mul_comm]

end SmallCaps.Grid

