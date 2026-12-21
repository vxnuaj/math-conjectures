import BinaryTriples
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Triples
variable {k : ℕ}

def renumber (k : ℕ) (d t : ℤ) :
    Sol k (rhs k d t) ≃ {x : Vec (width k) // 0 ≤ x ∧ A k *ᵥ x = b k d t} where
  toFun y := ⟨y.val ∘ ec k,fun _ => y.property.1 _,(equation _ d t).mpr
    (by simpa [Function.comp_assoc] using y.property.2)⟩
  invFun x := ⟨x.val ∘ (ec k).symm,fun _ => x.property.1 _,(equation _ d t).mp x.property.2⟩
  left_inv y := Subtype.ext (funext fun j => by simp)
  right_inv x := Subtype.ext (funext fun j => by simp)

def binaryEncode (hk : 0 < k) (d t : ℤ) :
    Sol k (rhs k d t) ≃ ↥(fiber (A k) (Icc 0 1) (b k d t)) where
  toFun y := ⟨(renumber k d t y).val,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨(renumber _ _ _ y).property.1,fun _ => binary hk d t y _⟩,
    (renumber _ _ _ y).property.2⟩⟩
  invFun x := (renumber k d t).symm ⟨x.val,(mem_Icc.mp (mem_filter.mp x.property).1).1,
    (mem_filter.mp x.property).2⟩
  left_inv y := (renumber k d t).symm_apply_apply y
  right_inv x := Subtype.ext (funext fun j => by simp [renumber])

theorem sameCounts (hk : 0 < k) (d t : ℤ) :
    Nat.card {x : Vec (width k) // 0 ≤ x ∧ A k *ᵥ x = b k d t} = countAt k d t ∧
    (fiber (A k) (Icc 0 1) (b k d t)).card = countAt k d t := by
  refine ⟨(Nat.card_congr (renumber k d t)).symm,?_⟩
  simpa [countAt,Nat.card_eq_fintype_card] using (Nat.card_congr (binaryEncode hk d t)).symm

theorem affine (k : ℕ) :
    b k 0 1 + b k 0 2 + b k 3 3 = (3:ℤ) • b k 1 2 :=
  funext fun i => congrFun (tripleMean k) (er k i)

theorem interior (k : ℕ) : ∃ z : Param (width k), (∀ i, 0 < z i ∧ z i < 1) ∧
    liftA (A k) *ᵥ z = liftV (b k 1 2) := by
  let x : Col k → ℤ := fun i => if i.1 = none then 1 else 2
  let y : All k → ℤ := Sum.elim x 1
  have e : M k *ᵥ y = (3:ℤ) • rhs k 1 2 := by
    unfold M
    rw [fromCols_mulVec,one_mulVec]
    change B k *ᵥ x + 1 = _
    funext i
    rcases i with _|⟨i,j⟩
    · rw [Pi.add_apply,act0]; rfl
    rw [Pi.add_apply,act]
    fin_cases j <;> rfl
  let v := y ∘ ec k
  have ev : A k *ᵥ v = (3:ℤ) • b k 1 2 := by
    rw [A,submatrix_mulVec_equiv,show v ∘ (ec k).symm = y by ext; simp [v],e]
    rfl
  refine ⟨(3:ℝ)⁻¹ • liftV v,?_,?_⟩
  · intro i
    have h : v i = 1 ∨ v i = 2 := by
      change y (ec k i) = 1 ∨ y (ec k i) = 2
      cases (ec k i) with
      | inl a => simp [y,x]; exact em _
      | inr a => exact Or.inl rfl
    rcases h with h|h <;> norm_num [liftV,h]
  rw [mulVec_smul,liftAction,ev]
  ext i
  simp [liftV]

theorem geometry (k : ℕ) :
    centralDim (A k) 0 1 (b k 1 2) = 2*k+2 ∧
    intervalDim (A k) (fun _ => Set.Ici 0) (b k 1 2) = 2*k+2 := by
  obtain ⟨z,hz,eq⟩ := interior k
  have h : (liftA (A k)).rank + centralDim (A k) 0 1 (b k 1 2) = width k :=
    sectionDim (Set.Subset.refl _) (fun _ hx => hx.2) hz eq
  have u : (liftA (A k)).rank + intervalDim (A k) (fun _ => Set.Ici 0) (b k 1 2) = width k :=
    sectionDim (realIncl (l := 0) (u := 1) (I := fun _ => Set.Ici 0)
      (fun _ _ hx => hx.1)) (fun _ hx => hx.2) hz eq
  have w := widthEq k; rw [tripleRank] at h u
  omega
end Mass.Triples
