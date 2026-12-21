module
public import PlanarCover.Bellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Converting pair resistance to the two directions of passage. -/
@[expose] public section
noncomputable section
namespace Cover.Law
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}

lemma H_pos (sc : SimpleConnected G) (n : 1 < Fintype.card V) {x v : V} (h : x ≠ v) :
    0 < H G v x := by
  have e := off sc h
  rw [lap] at e
  apply pos_of_mul_pos_right _ (degree_pos sc n x).le
  linarith only [e,degree_pos sc n x,
    sum_nonneg (s := G x) (f := H G v) fun y _ => H_nn sc v y]

lemma minimizing (sc : SimpleConnected G) {u v : V}
    {f : V → ℝ} (a : f u = 1) (b : f v = 0)
    (low : ∀ z, z ≠ u → z ≠ v → lap G f z = 0) :
    Voltage.capacity G u v = dir G f := by
  have bd : BddBelow (Voltage.unitCosts G u v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,_,rfl⟩
    exact Voltage.realE_nn _
  have hx : (Voltage.unitCosts G u v).Nonempty := ⟨_,f,a,b,rfl⟩
  unfold Voltage.capacity dir
  congr 1
  apply le_antisymm (csInf_le bd ⟨_,a,b,rfl⟩)
  apply le_csInf hx
  rintro _ ⟨g,d,e,rfl⟩
  have nn := dir_nonneg G (g-f)
  have zero : ∑ z, (g-f) z * lap G f z = 0 := by
    apply sum_eq_zero
    intro z _
    by_cases x : z = u
    · simp [x,d,a]
    by_cases y : z = v
    · simp [y,e,b]
    simp [low z x y]
  have eq : dir G (g-f) = dir G g - dir G f := by
    simp only [dir_eq G sc.2.1,Pi.sub_apply,lap_sub,sub_mul,mul_sub,sum_sub_distrib] at zero ⊢
    linarith only [zero,lap_sym sc f g]
  rw [eq,dir,dir] at nn
  linarith

/-- Commute times under the finite word law, with resistance defined
by the real variational principle on the underlying graph. -/
theorem commute (sc : SimpleConnected G) (n : 1 < Fintype.card V)
    {u v : V} (ne : u ≠ v) :
    H G v u + H G u v = vol G * Voltage.resistance G u v := by
  let d := H G v u + H G u v
  have p : 0 < d := add_pos (H_pos sc n ne) (H_pos sc n ne.symm)
  let f (z) := (H G v z - H G u z + H G u v)/d
  have a : f u = 1 := by simp [f,H_zero sc]; exact div_self p.ne'
  have b : f v = 0 := by simp [f,H_zero sc]
  have l (x) : lap G f x = (source G v x - source G u x)/d := by
    rw [← poisson sc,← poisson sc]
    simp only [lap,f,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,
      nsmul_eq_mul]
    ring
  have z (x) (i : x ≠ u) (j : x ≠ v) : lap G f x = 0 := by simp [l,source,i,j]
  have e : dir G f = vol G/d := by
    rw [dir_eq G sc.2.1,sum_eq_single u]
    · simp [a,l,source,ne]
    · intro x _ h
      by_cases i : x = v
      · simp [i,b]
      simp [z _ h i]
    · simp
  rw [Voltage.resistance,minimizing sc a b z,e]
  change d = _
  field_simp [(vol_pos sc n).ne']

/-- Expected hitting time from stationarity, as a function of the target. -/
def skew (G : V → Finset V) (v : V) :=
  (∑ z, H G v z * ((G z).card : ℝ))/vol G

lemma skew_nn (sc : SimpleConnected G) (x : V) : 0 ≤ skew G x :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (H_nn sc _ _) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem direction (sc : SimpleConnected G) (n : 1 < Fintype.card V) (v u : V) :
    H G v u - H G u v = skew G v - skew G u := by
  have e := lap_sym sc (H G v) (H G u)
  simp only [poisson sc,source,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true] at e
  rw [skew,skew,← sub_div,eq_div_iff (vol_pos sc n).ne']
  linarith

theorem kemeny (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V) :
    ∑ v, skew G v * (G v).card = ∑ v, H G v x * (G v).card := by
  have h := sum_congr (s₁ := (univ : Finset V)) rfl
    fun v _ => congrArg (· * ((G v).card : ℝ)) (direction sc n v x)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at h
  have e : skew G x * vol G = ∑ v, H G x v * ((G v).card : ℝ) :=
    div_mul_cancel₀ _ (vol_pos sc n).ne'
  unfold vol at e
  linarith only [h,e]

theorem total_skew (sc : SimpleConnected G) (n : 1 < Fintype.card V) (x : V) :
    ∑ v, skew G v ≤ expected G x * vol G := calc
  _ ≤ ∑ v, skew G v * (G v).card :=
    sum_le_sum fun v _ => le_mul_of_one_le_right (skew_nn sc v)
        (by exact_mod_cast card_pos.mpr (neighbors sc n v))
  _ = _ := kemeny sc n x
  _ ≤ _ := by
    rw [vol,mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (H_le sc n v x) (Nat.cast_nonneg _)

end Cover.Law
