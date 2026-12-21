import SmallCaps.BoxElimination
import SmallCaps.BoundaryBounds

/-! The support value of the unit ball of the absolute first moment,
computed by finite rational elimination. -/
noncomputable section
namespace SmallCaps.Grid
open Finset Real
variable {n : ℕ} {β : Fin n → ℕ} {v w : Vec n}

def signedQ (a : Bool) : ℚ := if a then 1 else -1

def test (f : Cube n → Bool) : Box.FormQ n :=
  (-1,fun i => (∑ x, signedQ (f x)*signedQ (x i))/(2:ℚ)^n)

def tests (n : ℕ) := univ.image (@test n)

def payoff (β : Fin n → ℕ) : Box.FormQ n :=
  (0,fun i => (β i:ℚ)^3-β i)

def supportQ (β : Fin n → ℕ) : ℚ := Box.best (tests n) (payoff β)

theorem test_eq (f : Cube n → Bool) (v : Vec n) :
    Box.eval (test f) v = -1 + E (fun x => (signedQ (f x):ℝ)*lin v x) := by
  rw [support_identity]
  simp only [Box.eval,test,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat,coeff,E]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  have he (x : Cube n) : (signedQ (x i):ℝ) = X x i := by
    cases h : x i <;> simp [X,signedQ,h]
  simp only [he]

theorem tests_iff (v : Vec n) : Box.good (tests n) v ↔ moment v ≤ 1 := by
  constructor
  · intro h
    let f : Cube n → Bool := fun x => decide (0 ≤ lin v x)
    have he (x : Cube n) : (signedQ (f x):ℝ)*lin v x = |lin v x| := by
      by_cases hi : 0 ≤ lin v x
      · simp [f,signedQ,hi,abs_of_nonneg hi]
      simp [f,signedQ,hi,abs_of_neg (lt_of_not_ge hi)]
    have hh := h.2 (test f) (mem_image_of_mem _ (mem_univ f))
    simp_rw [test_eq,he] at hh
    unfold moment
    linarith only [hh]
  intro h
  refine ⟨fun i => (coord_moment v i).trans h,?_⟩
  rintro _ hc
  obtain ⟨f,_,rfl⟩ := mem_image.mp hc
  have he : E (fun x => (signedQ (f x):ℝ)*lin v x) ≤ moment v := by
    apply E_le
    intro x
    cases hi : f x
    · simpa [signedQ] using neg_le_abs (lin v x)
    simpa [signedQ] using le_abs_self (lin v x)
  rw [test_eq]
  linarith only [he,h]

theorem payoff_eq (β : Fin n → ℕ) (v : Vec n) :
    Box.eval (payoff β) v = linearTerm β v := by
  simp [Box.eval,payoff,linearTerm]

theorem supportQ_spec (β : Fin n → ℕ) :
    (∃ u : Fin n → ℚ, moment (Box.realVec u) ≤ 1 ∧
        linearTerm β (Box.realVec u) = (supportQ β:ℝ)) ∧
    ∀ v, moment v ≤ 1 → linearTerm β v ≤ (supportQ β:ℝ) := by
  have h₀ : Box.good (tests n) (fun _ => 0) := (tests_iff _).mpr (by simp [moment,lin,E])
  obtain ⟨⟨u,hu,he⟩,hh⟩ := Box.best_spec _ (payoff β) ⟨_,h₀⟩
  constructor
  · refine ⟨u,(tests_iff _).mp hu,?_⟩
    rw [← payoff_eq,← Box.cast_value,he,supportQ]
  intro v hv
  rw [← payoff_eq]
  exact hh _ ((tests_iff _).mpr hv)

theorem scale_linear (β : Fin n → ℕ) (v : Vec n) (t : ℝ) :
    linearTerm β (fun i => t*v i) = t*linearTerm β v := by
  simp only [linearTerm,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem supportQ_abs (β : Fin n → ℕ) (hv : moment v ≤ 1) :
    |linearTerm β v| ≤ (supportQ β:ℝ) := by
  have hu := (supportQ_spec β).2
  rw [abs_le]
  refine ⟨?_,hu v hv⟩
  have he := hu (fun i => (-1)*v i) (by rw [moment_mul]; simpa using hv)
  rw [scale_linear,neg_one_mul] at he
  exact neg_le.mp he

theorem supportQ_bound (β : Fin n → ℕ) (w : Vec n) :
    |linearTerm β w| ≤ (supportQ β:ℝ)*moment w := by
  rcases (moment_positive w).eq_or_lt with hz|hp
  · have hn (i : Fin n) : w i=0 := abs_nonpos_iff.mp ((coord_moment w i).trans_eq hz.symm)
    simp [← hz,linearTerm,hn]
  have hi := supportQ_abs β (v:=fun i => (moment w)⁻¹*w i)
    (by rw [moment_mul,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne'])
  rw [scale_linear,abs_mul,abs_of_pos (by positivity),inv_mul_eq_div] at hi
  exact (div_le_iff₀ hp).mp hi

theorem supportQ_large (hh : 0 < H β) : 6 ≤ (supportQ β:ℝ) := by
  obtain ⟨v,hv,he⟩ := some_force hh
  exact he.trans (supportQ_abs β (moment_hi hv.unit.le))

theorem normSq_linear (hl : linearTerm β v ≠ 0) : 0 < normSq v := by
  by_contra! h
  have hn (i : Fin n) : v i = 0 := by
    have he : v i^2 ≤ 0 :=
      (single_le_sum (f:=fun j => v j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
    exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  exact hl (by simp [linearTerm,hn])

theorem supportQ_direction (hh : 0 < H β) :
    ∃ w : Vec n, Pattern β w ∧ |linearTerm β w| = (supportQ β:ℝ)*moment w := by
  obtain ⟨u,hu,he⟩ := (supportQ_spec β).1
  have hp := supportQ_large hh
  have hv := normSq_linear (show linearTerm β (Box.realVec u) ≠ 0 by linarith only [hp,he])
  let r := √(normSq (Box.realVec u))
  have hr : 0 < r := sqrt_pos.mpr hv
  have hs : r^2 = normSq (Box.realVec u) := sq_sqrt hv.le
  have hr' : r ≤ 2 := by
    nlinarith only [hs,hr,szarek (Box.realVec u),hu,moment_positive (Box.realVec u)]
  let w := fun i => r⁻¹*Box.realVec u i
  have hw : normSq w = 1 := by
    rw [show normSq w = (r⁻¹)^2 * normSq (Box.realVec u) by simp [w,normSq,mul_pow,← mul_sum],
      ← hs,← mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
  have hw' : |linearTerm β w| = r⁻¹*(supportQ β:ℝ) := by
    unfold w
    rw [scale_linear,he,abs_of_pos (mul_pos (by positivity) (by linarith only [hp]))]
  have hl : 1 ≤ |linearTerm β w| := by
    rw [hw',inv_mul_eq_div,le_div_iff₀ hr]
    linarith only [hp,hr']
  refine ⟨w,⟨hh,hw,hl⟩,le_antisymm (supportQ_bound β _) ?_⟩
  rw [hw']
  unfold w
  rw [moment_mul,abs_of_pos (by positivity),mul_comm (supportQ β:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu)
    (by linarith only [hp])

end SmallCaps.Grid
