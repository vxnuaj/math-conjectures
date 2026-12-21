import Ferrers.Monotone
open Matrix Finset
noncomputable section
namespace Ferrers
variable {X : Type} [Fintype X] [DecidableEq X]
def cols (W : Matrix X X ℝ) (A : Finset X) := W.submatrix id (fun i : A => i.val)
def spanP (W : Matrix X X ℝ) (A : Finset X) := proj (cols W A)
def vol (W : Matrix X X ℝ) (A : Finset X) := (cut (Wᴴ * W) A).det
def Free (W : Matrix X X ℝ) (A : Finset X) := ((cols W A)ᴴ * cols W A).PosDef

variable (W : Matrix X X ℝ) {A B : Finset X}
theorem proj_cut (h : Free W A) : Projection (spanP W A) ∧
    (spanP W A).trace = A.card := by
  simpa only [spanP,Fintype.card_coe] using proj_spec (cols W A) h

omit [DecidableEq X] in
theorem Free.mono (h : Free W A) (s : B ⊆ A) : Free W B := by
  let e : B → A := fun i => ⟨i.val,s i.property⟩
  have inj : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun a : A => a.val) he)
  exact PosDef.submatrix h inj

theorem fix_cols (h : Free W A) (s : B ⊆ A) :
    spanP W A * cols W B = cols W B := by
  let e : B → A := fun i => ⟨i.val,s i.property⟩
  exact congrArg (fun M : Matrix X A ℝ => M.submatrix id e) (proj_maps (cols W A) h)

theorem contain (h : Free W A) (s : B ⊆ A) :
    spanP W A * spanP W B = spanP W B ∧ spanP W B * spanP W A = spanP W B := by
  have e : spanP W A * spanP W B = spanP W B := by
    change spanP W A * (cols W B * _ * (cols W B)ᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fix_cols W h s]
    rfl
  refine ⟨e,?_⟩
  simpa only [conjTranspose_mul,(proj_cut W h).1.symm.eq,
    (proj_cut W (Free.mono W h s)).1.symm.eq] using congrArg Matrix.conjTranspose e

theorem union_formula (h : Free W A) (d : Disjoint A B) :
    vol W (A ∪ B) = vol W A * ((cols W B)ᴴ * (1 - spanP W A) * cols W B).det := by
  let f : A ⊕ B → ↥(A ∪ B : Finset X) := Sum.elim
    (fun i => ⟨i.val,mem_union_left _ i.property⟩)
    (fun i => ⟨i.val,mem_union_right _ i.property⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|b) (c|e) eq
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun i : ↥(A ∪ B : Finset X) => i.val) eq))
      · have he : a.val = e.val := congrArg Subtype.val eq
        exact (disjoint_left.mp d a.property (he.symm ▸ e.property)).elim
      · have he : b.val = c.val := congrArg Subtype.val eq
        exact (disjoint_left.mp d c.property (he ▸ b.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun i : ↥(A ∪ B : Finset X) => i.val) eq))
    · intro i
      rcases mem_union.mp i.property with l|r
      · exact ⟨Sum.inl ⟨i.val,l⟩,rfl⟩
      · exact ⟨Sum.inr ⟨i.val,r⟩,rfl⟩
  let U := cols W A
  let V := cols W B
  let M := Uᴴ * U
  have eq : (cut (Wᴴ * W) (A ∪ B)).submatrix f f =
      fromBlocks M (Uᴴ * V) (Vᴴ * U) (Vᴴ * V) := by
    ext (i|i) (j|j) <;> rfl
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (PosDef.det_pos h).ne'
  letI := invertibleOfIsUnitDet M unit
  unfold vol
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f bij),show (Equiv.ofBijective f bij :
    (A ⊕ B) → _) = f from rfl,eq,det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  change _ = M.det * (Vᴴ * (1 - U * M⁻¹ * Uᴴ) * V).det
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc]

theorem Projection.compl {P : Matrix X X ℝ} (h : Projection P) : Projection (1-P) := by
  refine ⟨PosSemidef.one.isHermitian.sub h.symm, ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.square, sub_self, sub_zero]

theorem residual_proj (h : Free W A) (s : B ⊆ A) :
    Projection (spanP W A - spanP W B) := by
  obtain ⟨l,r⟩ := contain W h s
  have p := (proj_cut W h).1
  have q := (proj_cut W (Free.mono W h s)).1
  refine ⟨p.symm.sub q.symm, ?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,p.square,q.square,l,r,sub_self,sub_zero]

theorem vol_transfer (ha : Free W A) (B : Finset X) :
    vol W A * vol ((1 - (spanP W A - spanP W (A ∩ B))) * W) B =
      vol W (A ∪ B) * vol W (A ∩ B) := by
  let I := A ∩ B
  let T := B \ A
  let R := 1 - (spanP W A - spanP W I)
  have hi : I ⊆ A := inter_subset_left
  have hr : Projection R := (residual_proj W ha hi).compl
  have fr : Free W I := Free.mono W ha hi
  have er : cols (R * W) I = cols W I := by
    change (1 - (spanP W A - spanP W I)) * cols W I = _
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,fix_cols W ha hi,
      fix_cols W fr (Subset.rfl),sub_self,sub_zero]
  have fri : Free (R * W) I := by unfold Free; rw [er];exact fr
  have e : R * (1 - spanP W I) * R = 1 - spanP W A := by
    obtain ⟨l,r⟩ := contain W ha hi
    have er' : R * spanP W I = spanP W I := by
      unfold R
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,l,(proj_cut W fr).1.square,sub_self,sub_zero]
    have e' : spanP W I * R = spanP W I := by
      unfold R
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,r,(proj_cut W fr).1.square,sub_self,sub_zero]
    rw [Matrix.mul_sub R 1 (spanP W I),Matrix.mul_one,er',Matrix.sub_mul,hr.square,e']
    unfold R
    abel
  have dis : Disjoint A T := disjoint_left.mpr fun _ h h2 => (mem_sdiff.mp h2).2 h
  have eu := union_formula W ha dis
  rw [show A ∪ T = A ∪ B from union_sdiff_self_eq_union] at eu
  have eb := union_formula (R * W) fri (dis.mono_left hi)
  rw [show I ∪ T = B by ext; simp [I,T];tauto] at eb
  have vi : vol (R * W) I = vol W I := congrArg (fun V : Matrix X I ℝ => (Vᴴ * V).det) er
  have ei : spanP (R * W) I = spanP W I := congrArg proj er
  rw [vi,ei,show cols (R * W) T = R * cols W T from rfl,conjTranspose_mul,
    hr.symm.eq,← Matrix.mul_assoc,Matrix.mul_assoc (cols W T)ᴴ,
    Matrix.mul_assoc (cols W T)ᴴ, e] at eb
  change vol W A * vol (R * W) B = _
  rw [eu,eb]
  ring

theorem vol_proj (hb : Free W B) {P : Matrix X X ℝ} (hp : Projection P) :
    vol ((1 - P) * W) B = vol W B * (1 - P * spanP W B * P).det := by
  let V := cols W B
  let M := Vᴴ * V
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (PosDef.det_pos hb).ne'
  have e : (1 - P * spanP W B * P).det = (1 - M⁻¹ * (Vᴴ * P * V)).det := by
    change (1 - P * (V * M⁻¹ * Vᴴ) * P).det = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P*V),
      Matrix.mul_assoc (P*V),det_one_sub_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P,hp.square]
  rw [e,show vol W B = M.det from rfl,← det_mul]
  change (( (1-P) * V)ᴴ * ((1-P)*V)).det = (M * _).det
  rw [conjTranspose_mul,hp.compl.symm.eq,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,
    hp.compl.square,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc M,mul_nonsing_inv _ hu,Matrix.one_mul]
end Ferrers
