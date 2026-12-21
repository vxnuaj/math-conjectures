import SmallCaps.GridWeights

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def steps (β : Fin n → ℕ) (S : Finset (Fin n)) := ∑ i ∈ S, β i ^ 2
def phase (β : Fin n → ℕ) (S : Finset (Fin n)) (t : ℝ) :=
  ∏ i ∈ S, cos (β i*t)

theorem steps_cast (β : Fin n → ℕ) (S : Finset (Fin n)) :
    (steps β S:ℝ) = load β S := by simp [steps,load]

theorem phase_le (β : Fin n → ℕ) (S : Finset (Fin n)) (t : ℝ) :
    |phase β S t| ≤ 1 := by
  rw [phase,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem phase_cost (β : Fin n → ℕ) (S : Finset (Fin n)) (ht : t ∈ arc) :
    |phase β S t - 1| ≤ 2*load β S*sin t^2 := by
  induction S using Finset.induction_on with
  | empty => simp [load,phase]
  | @insert i S hi ih =>
    rw [load,sum_insert hi,show phase β (insert i S) t = cos (β i*t)*phase β S t from
      prod_insert hi]
    apply (abs_sub_le _ (1*phase β S t) _).trans
    rw [← sub_mul,abs_mul,one_mul]
    unfold load at ih
    linarith only [mul_le_of_le_one_right (abs_nonneg (cos (β i*t)-1))
      (phase_le β S t),atom_cost (β i) ht,ih]

theorem steps_cost (β : Fin n → ℕ) (S : Finset (Fin n)) (ht : t ∈ arc) :
    |cos t^steps β S-1| ≤ 2*load β S*sin t^2 := by
  rw [← steps_cast]
  exact unit_cost _ ht

theorem tail_le (hs : S ⊆ rest β) : load β S ≤ R β :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem atom_replace (hi : i ∈ rest β) (ht : t ∈ arc) :
    |cos t^(β i^2)-cos (β i*t)-charge (β i)/12*sin t^4| ≤
      400*R β*charge (β i)*sin t^6 := by
  apply (theta_cost _ ht).trans
  have h1 : (β i:ℝ)^4 ≤ 2*charge (β i) := by
    have := charge_ge (rest_mem.mp hi)
    unfold charge at *
    linarith only [this,sq_nonneg (β i:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul (R_member hi) h1 (show 0 ≤ (β i:ℝ)^4 by positivity) (R_nn β)]

theorem phase_shift (hs : insert i S ⊆ rest β) (ht : t ∈ arc) :
    |phase β S t - cos t^steps β (insert i S)| ≤ 4*R β*sin t^2 := by
  apply (abs_sub_le _ 1 _).trans
  rw [abs_sub_comm 1]
  linarith only [steps_cost β (insert i S) ht,phase_cost β S ht,
    mul_le_mul_of_nonneg_right (tail_le hs) (sq_nonneg (sin t)),
    mul_le_mul_of_nonneg_right (tail_le ((subset_insert i S).trans hs)) (sq_nonneg (sin t))]

theorem replace (hs : S ⊆ rest β) (ht : t ∈ arc) :
    |cos t^steps β S - phase β S t - excess β S/12*sin t^4*cos t^steps β S| ≤
      500*R β*excess β S*sin t^6 := by
  induction S using Finset.induction_on with
  | empty => simp [steps,excess,phase]
  | @insert i S hi ih =>
    let F := cos t^steps β S
    let G := phase β S t
    let f := cos t^(β i^2)
    let g := cos (β i*t)
    let q := charge (β i)/12*sin t^4
    let L := F-G-excess β S/12*sin t^4*F
    have hi' := hs (mem_insert_self _ _)
    have h1 := ih ((subset_insert i S).trans hs)
    have h2 : |f*L| ≤ 500*R β*excess β S*sin t^6 := by
      have hf : |f| ≤ 1 := by
        rw [show f=cos t^(β i^2) from rfl,abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans h1
    have h3 : |(f-g-q)*G| ≤ 400*R β*charge (β i)*sin t^6 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (phase_le β S t)).trans (atom_replace hi' ht)
    have h4 : 0 ≤ q := by unfold q; have := charge_nn (β i); positivity
    have h5 : |q*(G-f*F)| ≤ q*(4*R β*sin t^2) := by
      rw [abs_mul,abs_of_nonneg h4]
      apply mul_le_mul_of_nonneg_left _ h4
      have he := phase_shift hs ht
      rw [steps,sum_insert hi,pow_add] at he
      exact he
    have eq : cos t^steps β (insert i S) = f*F := by rw [steps,sum_insert hi,pow_add]; rfl
    rw [eq,show phase β (insert i S) t = g*G from prod_insert hi,
      show excess β (insert i S) = charge (β i)+excess β S from sum_insert hi,
      show f*F-g*G-(charge (β i)+excess β S)/12*sin t^4*(f*F) =
        f*L+(f-g-q)*G+q*(G-f*F) by unfold q L; ring]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) h5)
    apply le_trans (add_le_add (add_le_add h2 h3) le_rfl)
    unfold q
    linarith only [mul_nonneg (R_nn β) (mul_nonneg (charge_nn (β i))
      (show 0 ≤ sin t^6 by positivity))]


theorem phase_core (β : Fin n → ℕ) (t : ℝ) :
    phase β (core β) t = cos t^count β := by
  rw [phase,count,← prod_const]
  exact prod_congr rfl fun i hi => by simp [core_mem.mp hi]

theorem phase_split (β : Fin n → ℕ) (t : ℝ) :
    cubeCos (coeffs β) t = cos t^count β * phase β (rest β) t := by
  rw [QI.signed_prod,← phase_core]
  exact (prod_mul_prod_compl (core β) (fun i => cos (β i*t))).symm

theorem size_split (β : Fin n → ℕ) : size β = count β+steps β (rest β) := by
  have hh := count_eq β
  rw [R,← steps_cast] at hh
  exact_mod_cast hh.symm

theorem lattice_compare (β : Fin n → ℕ) (ht : t ∈ arc) :
    |cos t^size β-cubeCos (coeffs β) t-H β/12*sin t^4*cos t^size β| ≤
      500*R β*H β*(sin t^6*cos t^count β) := by
  have he := replace (β := β) (subset_refl (rest β)) ht
  rw [H_rest] at he
  rw [size_split,pow_add,phase_split,← mul_sub,mul_left_comm (H β/12*sin t^4),
    ← mul_sub,abs_mul,abs_of_pos (pow_pos (cos_pos ht) _)]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg (cos_pos ht).le (count β))]

end SmallCaps.Grid

