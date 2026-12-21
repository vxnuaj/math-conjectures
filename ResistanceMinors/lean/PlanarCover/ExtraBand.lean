module
public import PlanarCover.Bands
/-! Complete joins with any number of extra vertices in the first nonsingleton layer. -/
@[expose] public section
namespace Cover.Voltage.Bands
open Finset
variable {u v : ℕ}

def padded (u v i : ℕ) := sizes u i + if i = 1 then v else 0

lemma padded_le (u v i : ℕ) : sizes u i ≤ padded u v i := Nat.le_add_right _ _

lemma padded_area (u v : ℕ) :
    Fintype.card (Pts (2*u+3) (padded u v)) = (2*u)^3+2+v := by
  have a := size_eq u
  rw [Fintype.card_sigma] at a ⊢
  simp only [Fintype.card_fin] at a ⊢
  rw [Fin.sum_univ_eq_sum_range (sizes u)] at a
  rw [Fin.sum_univ_eq_sum_range (padded u v)]
  simp only [padded,sum_add_distrib,a]
  simp [show 1 < 2*u+3+1 by omega]

lemma padded_price (u v : ℕ) (h : 2 ≤ u) :
    ∑ i ∈ range (2*u+3), step (padded u v) i ≤ 12/(2*(u:ℚ))^3 := by
  apply le_trans _ (series_bound h)
  refine sum_le_sum fun i _ => ?_
  have p (j) : (0:ℚ) < sizes u j := by exact_mod_cast sizes_pos h j
  have l (j) : (sizes u j:ℚ) ≤ padded u v j := by exact_mod_cast padded_le u v j
  exact one_div_le_one_div_of_le (mul_pos (p i) (p (i+1)))
    (mul_le_mul (l i) (l (i+1)) (p _).le ((p i).le.trans (l i)))

abbrev Extra (u v : ℕ) := Pts (2*u+3) (padded u v)
def expanded (u v : ℕ) : Extra u v → Finset (Extra u v) := joins (rank (2*u+3) (padded u v))

theorem any_padding (u v : ℕ) (h : 2 ≤ u) :
    SimpleConnected (expanded u v) ∧
    ∃ a b, a ≠ b ∧ (2*(u:ℝ))^4/12 <
      (distance (expanded u v) a b:ℝ) * capacity (expanded u v) a b := by
  let d := 2*u+3
  let w := padded u v
  let r := rank d w
  have hi (x : Extra u v) : r x ≤ d := Nat.le_of_lt_succ x.1.isLt
  have p (i : ℕ) : 0 < w i := (sizes_pos h i).trans_le (padded_le u v i)
  have lo (i : ℕ) (l : i ≤ d) : (part r i).Nonempty :=
    card_pos.mp ((p i).trans_eq (width d w i l).symm)
  obtain ⟨b,hb⟩ := card_eq_one.mp ((width d w 0 (by omega)).trans (by simp [w,padded,out_left]))
  obtain ⟨a,ha⟩ := card_eq_one.mp ((width d w d le_rfl).trans (by simp [w,d,padded,out_right]))
  have sc : SimpleConnected (expanded u v) := simple r lo hi b hb
  have ra : r a = d := (member r d a).mp (by rw [ha]; simp)
  have rb : r b = 0 := (member r 0 b).mp (by rw [hb]; simp)
  have ne : a ≠ b := by intro g; rw [g,rb] at ra; unfold d at ra; omega
  have far := level_bound r a b _ (distance_mem sc a b)
  rw [ra,rb,zero_add] at far
  have f' : 2*(u:ℝ) < distance (expanded u v) a b := by
    exact_mod_cast (by unfold d at far; omega : 2*u < distance (expanded u v) a b)
  let T : ℚ := (2*(u:ℚ))^3/12
  have low (f : Extra u v → ℚ) (ea : f a = 1) (eb : f b = 0) :
      2*T ≤ E (expanded u v) f := by
    have eq := series r hi (width d w) (fun i _ => p i) hb ha f (-T)
    rw [ea,eb] at eq
    have z := mul_le_mul_of_nonneg_left (padded_price u v h) (sq_nonneg T)
    have t : 0 < u := by omega
    have y : T^2*(12/(2*(u:ℚ))^3) = T := by
      unfold T
      field_simp
    rw [y] at z
    change 2*T ≤ E (joins r) f
    unfold w d at eq
    linarith only [eq,z]
  have cap := lower_capacity ne low
  unfold T at cap
  push_cast at cap
  refine ⟨sc,a,b,ne,?_⟩
  have z := capacity_pos sc ne
  linarith only [mul_lt_mul_of_pos_right f' z,
    mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 2*u by positivity)]

end Cover.Voltage.Bands

