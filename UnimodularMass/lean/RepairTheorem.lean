import RepairCompact
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable {Ω : Type} {B : Finset Ω} {p : Ω → ℝ} {t : I → ℝ} {A Z : Ω → Board J I}
  {x y : Ω} {U V : Board J I}

theorem exactAtMin (pos : ∀ x ∈ B, 0 < p x) (norm : ∑ x ∈ B, p x = 1)
    (fixed : ∀ x ∈ B, ∀ y ∈ B, ∀ j, col (A x) j = col (A y) j)
    (hz : Z ∈ feasible B p A (goal B p A))
    (min : IsMinOn (error B p (goal B p A)) (feasible B p A (goal B p A)) Z) :
    ∀ x ∈ B, ∀ i, row (Z x) i = goal B p A i := by
  classical
  let t := goal B p A
  obtain ⟨box,columns,eq,cap⟩ := hz
  simp only [Set.mem_iInter,Set.mem_setOf_eq] at columns
  have ingrid (ω) : Z ω ∈ Set.Icc 0 1 := ⟨box.1 ω,box.2 ω⟩
  intro ω hω i
  by_contra n
  obtain ⟨⟨x,hx,gt⟩,⟨y,hy,lt⟩⟩ := opposite pos norm eq n hω
  have ne : x ≠ y := by rintro rfl; exact (lt.trans gt).false
  have same (j) : col (Z x) j = col (Z y) j := by
    rw [columns x hx,columns y hy]
    exact fixed x hx y hy j
  obtain ⟨ε,he,U,hu,V,hv,cu,cv,cons,drop,bd⟩ :=
    pair (pos x hx) (pos y hy) (ingrid x) (ingrid y) same t gt lt (A x) (A y)
  let W := patch Z x y U V
  have reduce : error B p t W + 2*ε ≤ error B p t Z := by
    unfold W
    linarith only [patchError hx hy ne p t Z U V,drop]
  have costBound : cost B p A W ≤ cost B p A Z + scale I*(2*ε) := by
    unfold W
    linarith only [patchCost hx hy ne p A Z U V,bd]
  have admissible : W ∈ feasible B p A t := by
    have boxW (z) : W z ∈ Set.Icc 0 1 := by
      unfold W patch
      split_ifs
      · exact hu
      · exact hv
      exact ingrid z
    refine ⟨⟨fun z => (boxW z).1,fun z => (boxW z).2⟩,?_,
      (patchMean hx hy ne cons).trans eq,?_⟩
    · simp only [Set.mem_iInter,Set.mem_setOf_eq]
      intro z hz j
      unfold W patch
      split
      next e => rw [e,cu,columns x hx]
      split
      next e => rw [e,cv,columns y hy]
      exact columns z hz j
    · have sc : 0 ≤ scale I := by
        have c : (1:ℝ) ≤ Fintype.card I := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
        unfold scale
        linarith
      change cost B p A Z + scale I * error B p t Z ≤ scale I * error B p t A at cap
      change cost B p A W + scale I * error B p t W ≤ scale I * error B p t A
      linarith only [cap,costBound,mul_le_mul_of_nonneg_left reduce sc]
  have lower : error B p t Z ≤ error B p t W := min admissible
  linarith only [reduce,lower,he]

theorem correct (pos : ∀ x ∈ B, 0 < p x) (norm : ∑ x ∈ B, p x = 1)
    (box : A ∈ Set.Icc 0 1) (fixed : ∀ x ∈ B, ∀ y ∈ B, ∀ j, col (A x) j = col (A y) j) :
    ∃ Z ∈ Set.Icc (0 : Ω → Board J I) 1, (∀ x ∈ B, ∀ j, col (Z x) j = col (A x) j) ∧
    mean B p Z = mean B p A ∧ (∀ x ∈ B, ∀ i, row (Z x) i = goal B p A i) ∧
    cost B p A Z ≤ scale I * error B p (goal B p A) A := by
  let t := goal B p A
  obtain ⟨Z,hz,min⟩ := (compact B p A t).exists_isMinOn ⟨A,start B p t box⟩
    (continuousError B p t).continuousOn
  have rows := exactAtMin pos norm fixed hz min
  have zero : error B p t Z = 0 := by
    apply sum_eq_zero
    intro x hx
    have e : loss t (Z x) = 0 := sum_eq_zero fun i _ => by rw [rows x hx]; simp [t]
    rw [e,mul_zero]
  obtain ⟨hZ,c,eq,bd⟩ := hz
  refine ⟨Z,hZ,by simpa only [Set.mem_iInter,Set.mem_setOf_eq] using c,eq,rows,?_⟩
  change cost B p A Z + scale I * error B p t Z ≤ scale I * error B p t A at bd
  rwa [zero,mul_zero,add_zero] at bd
end Mass.Repair
