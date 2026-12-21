module
public import PlanarCover.OrderMaximum
import Mathlib.Tactic.FieldSimp
/-! Defect bounds in the fixed order problem. Both deficit terms
are normalized by the actual graph order, including the endpoints. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Real Filter Topology

private lemma split_defect {X Y a b : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : X+Y ≤ 1) (p : 2*a+b ≤ 1) :
    let T := (4*X*Y)^2*(27*a^2*b)
    (X-Y)^2 ≤ 1-T ∧ (1-3*a)^2 ≤ 1-T := by
  have d : 4*X*Y ≤ 1-(X-Y)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  have m : 4*X*Y ≤ 1 := by linarith only [d,sq_nonneg (X-Y)]
  have z : (4*X*Y)^2 ≤ 4*X*Y := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 4*X*Y)
  have u : 27*a^2*b ≤ 1-(1-3*a)^2 := by
    linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg a),
      mul_nonneg ha (sq_nonneg (1-3*a))]
  have v : 27*a^2*b ≤ 1 := by linarith only [u,sq_nonneg (1-3*a)]
  constructor
  · linarith only [d,z,mul_le_mul_of_nonneg_left v (sq_nonneg (4*X*Y))]
  · linarith only [u,mul_le_mul_of_nonneg_right (z.trans m) (by positivity : 0 ≤ 27*a^2*b)]

/-- The order and the graph are free to vary along the sequence. -/
structure Specimen where
  V : Type
  [fv : Fintype V]
  [dv : DecidableEq V]
  G : V → Finset V
  sc : SimpleConnected G
  a : V
  b : V
  ne : a ≠ b

namespace Specimen
attribute [instance] fv dv
variable (z : Specimen)

def N := Fintype.card z.V
def D := distance z.G z.a z.b
def C := capacity z.G z.a z.b
def w := profile (label z.G z.a z.b z.D)
def x : ℝ := outer z.w (z.D-4)
def y : ℝ := middle z.w (z.D-4)
def rate := (z.D:ℝ)*z.C/(z.N:ℝ)^(4/3:ℝ)
def core := ((z.D:ℝ)-4)*z.C/(z.N:ℝ)^(4/3:ℝ)
def X := z.x/z.N
def Y := z.y/z.N
def A := 2*z.C/z.x

lemma C_pos : 0 < z.C := capacity_pos z.sc z.ne
lemma C_le : 2*z.C ≤ z.N := complete_bound z.ne
lemma N_pos : (0:ℝ) < z.N := by linarith only [z.C_pos,z.C_le]

lemma defect (e : 0 < z.core) :
    z.x+z.y+2 = z.N ∧ 0 < z.x ∧
    (z.X-z.Y)^2 ≤ 1-(12*z.core)^3 ∧ (1-3*z.A)^2 ≤ 1-(12*z.core)^3 := by
  have cp := z.C_pos
  have np := z.N_pos
  have gt : 4 < z.D := by
    by_contra! h
    have v : (z.D:ℝ) ≤ 4 := by exact_mod_cast h
    exact e.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) cp.le) (by positivity))
  let s := z.D-4
  have eq : z.D = s+4 := by unfold s;omega
  have h : 0 < z.x ∧ 0 < z.y ∧ z.x+z.y+2 = z.N ∧
      4/z.x+(s:ℝ)^3/z.y^2 ≤ z.C⁻¹ := by
    unfold x y w
    rw [eq,show s+4-4=s by omega]
    exact named_cost z.sc z.ne eq
  obtain ⟨hx,hy,n,q⟩ := h
  let b := (s:ℝ)^3*z.C/z.y^2
  have p : 2*z.A+b ≤ 1 := by
    rw [← one_div,le_div_iff₀ cp] at q
    unfold A b
    simp only [div_eq_mul_inv] at q ⊢
    linarith only [q]
  have xy : z.X+z.Y ≤ 1 := by
    rw [X,Y,← add_div,div_le_iff₀ np]
    linarith only [n]
  have r := split_defect (show 0 < z.X by unfold X;positivity)
    (show 0 < z.Y by unfold Y;positivity)
    (show 0 ≤ z.A by unfold A;positivity)
    (show 0 ≤ b by unfold b;positivity) xy p
  have m : (12*z.core)^3 = (4*z.X*z.Y)^2*(27*z.A^2*b) := by
    unfold core X Y A b
    rw [eq,mul_pow,div_pow,cube_power _ np.le]
    push_cast
    field_simp
    ring
  rw [m]
  exact ⟨n,hx,r⟩
end Specimen
end Cover.Voltage.Bands
end
