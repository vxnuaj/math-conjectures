import CountableMean
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {I : Fin n → Set ℤ} {a b : Vec r}

def points (A : Mat r n) (I : Fin n → Set ℤ) (a : Vec r) :=
  {x : Vec n | (∀ i, x i ∈ I i) ∧ A *ᵥ x = a}

/-- Dickson's lemma transfers infinitude without a recession-cone argument. -/
theorem finiteAll (box : ∀ i, (I i).OrdConnected)
    (fin : (points A I a).Finite) (ne : (points A I a).Nonempty) (b : Vec r) :
    (points A I b).Finite := by
  classical
  obtain ⟨u,hu,eq⟩ := ne
  by_contra inf
  let x := Set.Infinite.natEmbedding (points A I b) inf
  let v (j : ℕ) (i : Fin n) := (((x j).val i-u i).toNat,(u i-(x j).val i).toNat)
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq v
  let y (j : ℕ) := u + ((x (g j)).val - (x (g 0)).val)
  have hy (j : ℕ) : y j ∈ points A I a := by
    constructor
    · intro i
      have e := hg 0 j (Nat.zero_le _) i
      have e1 := e.1
      have e2 := e.2
      simp only [v] at e1 e2
      have h := (x (g j)).property.1 i
      simp only [y,Pi.add_apply,Pi.sub_apply]
      rcases le_total ((x (g j)).val i) (u i) with l|l
      · apply (box i).out h (hu i); constructor <;> omega
      · apply (box i).out (hu i) h; constructor <;> omega
    · rw [show y j = _ from rfl,mulVec_add,mulVec_sub,eq,(x (g j)).property.2,
        (x (g 0)).property.2,sub_self,add_zero]
  have inj : Function.Injective (fun j => (⟨y j,hy j⟩ : points A I a)) := by
    intro j k e
    have t : y j = y k := congrArg Subtype.val e
    exact g.injective (x.injective (Subtype.ext (sub_left_inj.mp (add_left_cancel t))))
  letI := fin.fintype
  letI : Finite ℕ := Finite.of_injective _ inj
  exact not_finite ℕ

theorem enclose (box : ∀ i, (I i).OrdConnected) (T : Finset (Vec r))
    (fin : ∀ y, (points A I y).Finite)
    (ne : ∃ y ∈ T, (points A I y).Nonempty) :
    ∃ l u : Vec n, (∀ i, Set.Icc (l i) (u i) ⊆ I i) ∧
    ∀ y ∈ T, (↑(fiber A (Icc l u) y) : Set (Vec n)) = points A I y := by
  classical
  let S := ⋃ y ∈ (↑T : Set (Vec r)), points A I y
  have fs : S.Finite := T.finite_toSet.biUnion fun y _ => fin y
  have non : fs.toFinset.Nonempty := by
    obtain ⟨y,hy,x,hx⟩ := ne
    exact ⟨x,fs.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨y,hy,hx⟩)⟩
  have inside (x) (hx : x ∈ fs.toFinset) : ∀ i, x i ∈ I i := by
    obtain ⟨y,_,h⟩ := Set.mem_iUnion₂.mp (fs.mem_toFinset.mp hx)
    exact h.1
  choose L hl low using fun i : Fin n => exists_min_image fs.toFinset (fun x => x i) non
  choose U hu high using fun i : Fin n => exists_max_image fs.toFinset (fun x => x i) non
  have sub (i) := (box i).out (inside _ (hl i) i) (inside _ (hu i) i)
  refine ⟨fun i => L i i,fun i => U i i,sub,fun y hy => ?_⟩
  ext x
  simp only [Finset.mem_coe,fiber,mem_filter,mem_Icc,points,Set.mem_setOf]
  refine ⟨fun h => ⟨fun i => sub i ⟨h.1.1 i,h.1.2 i⟩,h.2⟩,fun h => ?_⟩
  have mem := fs.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨y,hy,h⟩)
  exact ⟨⟨fun i => low i x mem,fun i => high i x mem⟩,h.2⟩

end Mass.Counting
