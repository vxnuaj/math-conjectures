import Question
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.BigOperators

/- A second interpretation of Question 1.6 using the conventions of the public
   Left to Solve statement arxiv-2609.39917 (contributor @romechenko).
   See the accompanying comparison for a direct type check against the target.
   No declarations or proofs from the outside project are imported. -/

noncomputable section
set_option autoImplicit false
open scoped ENNReal
open Matrix Finset
namespace RefereeCheck
variable {m n : ℕ}

def maximal (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (i : Fin (M.map (Int.cast : ℤ → ℚ)).rank ↪ Fin m)
    (j : Fin (M.map (Int.cast : ℤ → ℚ)).rank ↪ Fin n),
    (M.submatrix i j).det ∈ ({-1, 0, 1} : Set ℤ)

def cardinal (M : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) : ℝ≥0∞ :=
  (Set.encard {x : Fin n → ℕ | M *ᵥ (fun i => (x i : ℤ)) = y} : ℝ≥0∞)

open Classical in
def productOfCounts (M : Matrix (Fin m) (Fin n) ℤ) (p : (Fin m → ℤ) → ℝ) : ℝ≥0∞ :=
  if ∃ y, 0 < p y ∧ cardinal M y = 0 then 0
  else ⨆ s : Finset (Fin m → ℤ), ∏ y ∈ s, (cardinal M y) ^ p y

theorem finiteCardinal (M : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ)
    (fin : (feasible M y).Finite) :
    cardinal M y = ENNReal.ofReal (count M y) := by
  let S := {x : Fin n → ℕ | M *ᵥ (fun i => (x i : ℤ)) = y}
  have back (x : ↥(feasible M y)) : (fun i => ((x.val i).toNat : ℤ)) = x.val :=
    funext fun i => Int.toNat_of_nonneg (x.property.1 i)
  let e : S ≃ ↥(feasible M y) :=
    { toFun := fun x => ⟨fun i => (x.val i : ℤ),fun i => Int.natCast_nonneg _,x.property⟩
      invFun := fun x => ⟨fun i => (x.val i).toNat,show M *ᵥ _ = y by
        simpa only [back x] using x.property.2⟩
      left_inv := fun x => Subtype.ext (funext fun i => Int.toNat_natCast _)
      right_inv := fun x => Subtype.ext (back x) }
  change (S.encard : ℝ≥0∞) = _
  rw [Set.encard_congr e,← fin.cast_ncard_eq,ENat.toENNReal_coe]
  unfold count
  rw [Nat.card_coe_set_eq,ENNReal.ofReal_natCast]

def publicClaim : Prop :=
  ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ), maximal M →
    ∀ (p : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
      (∀ y, 0 ≤ p y) → HasSum p 1 →
      (∀ i, HasSum (fun y => p y * (y i : ℝ)) (b i : ℝ)) →
      productOfCounts M p ≤ cardinal M b

theorem publicNegative : ¬ publicClaim := by
  classical
  intro claim
  obtain ⟨M,p,b,g,_,_,tu,fin,nn,norm,supp,mean,pos,hb,prod,gap⟩ := question16
  have minors : maximal M := by
    intro i j
    obtain ⟨v,hv⟩ := tu _ i j i.injective j.injective
    rw [← hv]
    cases v <;> simp
  have bound := claim _ _ M minors p b nn norm mean
  have active : ¬ ∃ y, 0 < p y ∧ cardinal M y = 0 := by
    rintro ⟨y,hy,z⟩
    rw [finiteCardinal M y (fin y)] at z
    exact (ENNReal.ofReal_pos.mpr (pos y hy)).ne' z
  rw [productOfCounts,if_neg active,finiteCardinal M b (fin b)] at bound
  have hp : g = ∏ y ∈ supp.toFinset, (count M y) ^ p y := by
    apply prod.unique
    apply hasProd_prod_of_ne_finset_one
    intro y hy
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hy
    simp [hy]
  have count_nn (y) : 0 ≤ count M y := by unfold count; positivity
  have exceed := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mpr gap
  apply (not_le_of_gt exceed)
  refine le_trans ?_ bound
  refine le_trans ?_ (le_iSup (fun s : Finset (Fin 169 → ℤ) =>
    ∏ y ∈ s, (cardinal M y) ^ p y) supp.toFinset)
  rw [hp,ENNReal.ofReal_prod_of_nonneg (fun y _ => Real.rpow_nonneg (count_nn y) _)]
  apply le_of_eq
  exact prod_congr rfl fun y _ => by
    rw [finiteCardinal M y (fin y), ENNReal.ofReal_rpow_of_nonneg (count_nn y) (nn y)]

end RefereeCheck
