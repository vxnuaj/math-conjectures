import BinaryLayers
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Tables.Binary

/-- An order-two inequality on all of ℤ is preserved by adding one bit. -/
structure Band (f : ℤ → ℝ) (n : ℕ) : Prop where
  nn : ∀ i, 0 ≤ f i
  pos : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 < f i
  det : ∀ i j, i ≤ j → f (i-1)*f (j+1) ≤ f i * f j

variable {f : ℤ → ℝ} {n : ℕ}

theorem Band.step (u : Band f n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Band (fun i => a*f i + b*f (i-1)) (n+1) := by
  refine ⟨fun _ => add_nonneg (mul_nonneg ha.le (u.nn _)) (mul_nonneg hb.le (u.nn _)),?_,?_⟩
  · intro i hi le
    by_cases e : i ≤ (n:ℤ)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (u.pos i hi e)) (mul_nonneg hb.le (u.nn _))
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (u.nn _))
      (mul_pos hb (u.pos _ (by omega) (by omega)))
  intro i j le
  rw [add_sub_cancel_right]
  have x : f (i-1-1)*f (j+1) ≤ f i * f (j-1) := by
    apply (u.det (i-1) j (by omega)).trans
    rcases le.eq_or_lt with rfl|lt
    · rw [mul_comm]
    simpa using u.det i (j-1) (by omega)
  have y : f (i-1-1)*f j ≤ f (i-1) * f (j-1) := by simpa using u.det (i-1) (j-1) (by omega)
  linear_combination a^2 * u.det i j le + a*b * x + b^2 * y

theorem Band.site (u : Band f n) : Site f 0 n :=
  ⟨u.pos,fun i _ _ => by rw [sq]; exact u.det i i le_rfl⟩

def atZ (P : ℝ[X]) (i : ℤ) : ℝ := if i < 0 then 0 else P.coeff i.toNat

theorem atOne (i : ℤ) : atZ 1 i = if i = 0 then 1 else 0 := by
  rw [atZ,coeff_one]
  split_ifs <;> first | rfl | omega

theorem unitBand : Band (atZ 1) 0 := by
  constructor
  · intro i; rw [atOne]; split <;> norm_num
  · intro i hi h; rw [atOne,if_pos (by omega)]; exact one_pos
  intro i j le
  simp only [atOne]
  split_ifs <;> norm_num <;> omega

theorem atMul (a b : ℝ) (P : ℝ[X]) (i : ℤ) :
    atZ ((C a + C b*X)*P) i = a*atZ P i + b*atZ P (i-1) := by
  rcases lt_trichotomy i 0 with lt|rfl|gt
  · simp [atZ,lt,show i-1 < 0 by omega]
  · simp [atZ]
  have e : i.toNat = (i-1).toNat+1 := by omega
  rw [add_mul,mul_assoc,atZ,if_neg (by omega),coeff_add,coeff_C_mul,coeff_C_mul,e,
    coeff_X_mul,atZ,atZ,if_neg (by omega),if_neg (by omega),e]

theorem bitBand {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Band (atZ (∏ i ∈ S, (C (a i)+C (b i)*X))) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using unitBand
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    simpa only [funext (atMul (a i) (b i) (∏ j ∈ S, (C (a j)+C (b j)*X)))] using
      ih.step (ha i) (hb i)
end Mass.Tables.Binary
