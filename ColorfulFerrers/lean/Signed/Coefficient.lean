import Signed.Two

/-!
# Necessary coefficient in the failure bound

The examples have grid side length `m+3`. This indexes the full sequence
of lengths from three onward, and avoids degenerate small grids when
forming a limit of the actual ratios.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Ferrers.Signed
namespace Uniform

abbrev Labels (I : Type) (n : ℕ) : I → Type := fun _ => Fin n

def units (I : Type) (n : ℕ) : ∀ i, Labels I n i → ℝ := fun _ _ => 1

def law (I : Type) (n : ℕ) [NeZero n] : Law (Labels I n) :=
  normal (units I n) (fun _ _ => one_pos)

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
  (e : I ≃ Fin (Fintype.card I)) {n : ℕ} [NeZero n]

def beta (F : Finset (Point (Labels I n))) :=
  Stab.failure (law I n) univ (fun z => z ∉ F)

def ratio (F : Finset (Point (Labels I n))) :=
  tau e (units I n) F / tau e (units I n) univ / ridgeProduct (law I n) F

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem mass (i : I) (v : Fin n) : (law I n).p i v = 1 / (n : ℝ) := by
  simp [law,normal,units,Labels]

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem odds (i : I) (v w : Fin n) :
    (law I n).odds i v w = 1 / ((n:ℝ)-1)^2 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have he : 1 - 1 / (n:ℝ) = ((n:ℝ) - 1) / n := by field_simp
  rw [Law.odds,mass,mass,he,← sq,← sq,div_pow,div_pow,one_pow,
    div_div_div_cancel_right₀ (pow_ne_zero _ hn)]

theorem uniform_pair (a b : I → Fin n) (h : ∀ i, a i ≠ b i) (hn : 3 ≤ n) :
    let F := removePair (V := Labels I n) a b
    0 < ridgeProduct (law I n) F ∧ 0 < ratio e F ∧ ratio e F < 1 ∧
      beta F = (2 / (n:ℝ)^2)^(Fintype.card I) ∧
      1 - ratio e F = 1 / ((n:ℝ) - 1)^(2*Fintype.card I) := by
  intro F
  obtain ⟨hp,hd⟩ := two_deficit e (units I n) (fun _ _ => one_pos) a b h
  change 1 - ratio e F = ∏ i, (law I n).odds i (a i) (b i) at hd
  simp only [odds,prod_const,card_univ,div_pow,one_pow,← pow_mul] at hd
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hi : 0 < Fintype.card I := Fintype.card_pos
  have hgt : 1 < ((n:ℝ)-1)^(2*Fintype.card I) :=
    one_lt_pow₀ (by linarith) (by positivity)
  have hpos := zero_lt_one.trans hgt
  have hlt := (div_lt_one hpos).mpr hgt
  have hdpos := one_div_pos.mpr hpos
  refine ⟨hp,by linarith,by linarith,?_,hd⟩
  unfold beta F
  rw [omitted_pair,pair_failure a b h]
  simp only [mass]
  rw [← card_univ,← prod_const]
  exact prod_congr rfl fun _ _ => by ring

def exampleFamily (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) :
    Finset (Point (Labels I (m+3))) :=
  removePair (fun _ => 0) (fun _ => 1)

theorem example_exact (m : ℕ) :
    let F := exampleFamily I m
    let n : ℝ := ↑(m+3 : ℕ)
    0 < ridgeProduct (law I (m+3)) F ∧ 0 < ratio e F ∧ ratio e F < 1 ∧
      beta F / (1 - ratio e F) = (2 * (1 - 1/n)^2)^(Fintype.card I) := by
  let n : ℝ := ↑(m+3 : ℕ)
  have hn : n ≠ 0 := by unfold n; positivity
  obtain ⟨hp,hr,hs,hb,hd⟩ :=
    uniform_pair e (n := m+3) (fun _ => 0) (fun _ => 1) (fun _ => by simp) (by omega)
  refine ⟨hp,hr,hs,?_⟩
  rw [exampleFamily,hb,hd,one_div,div_inv_eq_mul,pow_mul,← mul_pow]
  congr 1
  change 2 / n^2 * (n-1)^2 = 2 * (1 - 1/n)^2
  field_simp

/-- The limit concerns the actual failure probability and the signed tree ratio. -/
theorem coefficient_limit :
    Tendsto (fun m => beta (exampleFamily I m) / (1 - ratio e (exampleFamily I m)))
      atTop (𝓝 ((2:ℝ) ^ Fintype.card I)) := by
  have ht : Tendsto (fun m : ℕ => ((m+3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have h := ((((ht.const_div_atTop 1).const_sub 1).pow 2).const_mul 2).pow (Fintype.card I)
  simp only [sub_zero,one_pow,mul_one] at h
  exact h.congr' (Eventually.of_forall fun m => (example_exact e m).2.2.2.symm)

/-- Even a bound restricted to positive strict ratios on uniform equal-sided
grids must use a coefficient at least `2^d`. -/
theorem coefficient_lower (C : ℝ)
    (h : ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ F : Finset (Point (Labels I n)),
      0 < ridgeProduct (law I n) F → 0 < ratio e F → ratio e F < 1 →
      beta F ≤ C * (1 - ratio e F)) :
    (2:ℝ) ^ Fintype.card I ≤ C := by
  refine le_of_tendsto (coefficient_limit e) (Eventually.of_forall fun m => ?_)
  obtain ⟨hp,hr,hs,_⟩ := example_exact e m
  exact (div_le_iff₀ (sub_pos.mpr hs)).mpr (h (m+3) (by omega) _ hp hr hs)

end Uniform
end Ferrers.Signed
