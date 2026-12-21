import Ferrers.Increment
open Matrix Finset
noncomputable section
namespace Ferrers
variable {J : Type} [Fintype J] {X : Type} [Fintype X] [DecidableEq X]

def load (S : J → Finset X) (p : J → ℝ) (i : X) :=
  ∑ j, if i ∈ S j then p j else 0

def mix (Q : J → Matrix X X ℝ) (p : J → ℝ) := ∑ j, p j • Q j

def vert (S : J → Finset X) (p : J → ℝ) := ∏ i, (1-load S p i)

def bump [DecidableEq J] (p : J → ℝ) (j : J) (r : ℝ) (k : J) :=
  p k + if k = j then r else 0

omit [Fintype X] in
theorem load_bump [DecidableEq J] (S : J → Finset X) (p : J → ℝ) (j : J) (r : ℝ) (i : X) :
    load S (bump p j r) i = load S p i + if i ∈ S j then r else 0 := by
  unfold load
  simp_rw [← sum_filter]
  simp only [bump,sum_add_distrib,sum_ite_eq',mem_filter,mem_univ,true_and]

theorem vert_pos (S : J → Finset X) (p : J → ℝ) (h : ∀ i, load S p i < 1) :
    0 < vert S p := prod_pos fun i _ => sub_pos.mpr (h i)

theorem vert_bump [DecidableEq J] (S : J → Finset X) (p : J → ℝ) (j : J) (r : ℝ)
    (h : ∀ i, load S p i < 1) :
    vert S (bump p j r) = vert S p * ∏ i ∈ S j, (1-r/(1-load S p i)) := by
  have he : S j = univ.filter (fun i => i ∈ S j) := by simp
  unfold vert
  conv_rhs => rhs; rw [he,prod_filter]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [load_bump]
  split
  · have hn := sub_pos.mpr (h i)
    field_simp
    ring
  · simp

omit [Fintype X] [DecidableEq X] in
theorem mix_bump [DecidableEq J] (Q : J → Matrix X X ℝ) (p : J → ℝ) (j : J) (r : ℝ) :
    mix Q (bump p j r) = mix Q p + r • Q j := by
  unfold mix bump
  simp [add_smul,sum_add_distrib,ite_smul]

variable {n : ℕ}

theorem step_mix [DecidableEq J] (Q : J → Matrix (Fin n) (Fin n) ℝ)
    (S : J → Finset (Fin n)) (p : J → ℝ) (j : J) (r : ℝ) (hr : 0 < r)
    (hq : ∀ j, Projection (Q j)) (eq : Q j = diagOn (S j))
    (dom : Dominates (fun i => mix Q p i i) (load S p))
    (init : Initial (S j)) (ord : ∀ i ∈ S j, ∀ k ∈ S j, i ≤ k → load S p k ≤ load S p i)
    (hb : ∀ i, load S (bump p j r) i < 1)
    (pd : (1 - mix Q (bump p j r)).PosDef) :
    (1 - mix Q (bump p j r)).det / vert S (bump p j r) ≤
    (1 - mix Q p).det / vert S p := by
  have hl (i) : load S p i < 1 := by
    have h := hb i
    rw [load_bump] at h
    split at h <;> linarith
  have hp : (1 - mix Q p).PosDef := by
    have h := pd.add_posSemidef ((hq j).psd.smul hr.le)
    rwa [mix_bump,← sub_sub,sub_add_cancel] at h
  rw [mix_bump,← sub_sub,eq] at pd ⊢
  have h := step_comparison (mix Q p) (S j) init (load S p) r hr ord
    (fun i hi => by have e := hb i; rw [load_bump,if_pos hi] at e; linarith) dom hp pd.posSemidef
  rw [div_le_iff₀ (vert_pos _ _ hb),vert_bump _ _ _ _ hl,← mul_assoc,
    div_mul_cancel₀ _ (vert_pos _ _ hl).ne']
  exact h

variable [LinearOrder J]
omit [Fintype J] [DecidableEq X] in
theorem unstack (S : J → Finset X) (p : J → ℝ) (W : Matrix X X ℝ) :
    sliced p (fun j => W.submatrix id (fun a : S j => a.val)) = stack p S (Wᴴ * W) := by
  let V := fun j => W.submatrix id (fun a : S j => a.val)
  have hv (j) : (V j)ᴴ * V j = cut (Wᴴ * W) (S j) := rfl
  ext ⟨j,a⟩ ⟨k,b⟩
  have mul : ((pack p V)ᴴ * pack p V) ⟨j,a⟩ ⟨k,b⟩ =
      Real.sqrt (p j) * Real.sqrt (p k) * (Wᴴ * W) a.val b.val := by
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, pack, catCols, of_apply,
      Matrix.smul_apply, smul_eq_mul,V,submatrix_apply,id_eq,mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [sliced, Matrix.sub_apply, mul]
  by_cases h : j = k
  · subst k
    rw [blockDiagonal'_apply_eq]
    change cut (Wᴴ * W) (S j) a b - _ = _
    simp [stack,axis,cut,sub_mul]
  · rw [blockDiagonal'_apply_ne (fun l => (V l)ᴴ * V l) a b h]
    simp [stack,axis,h]

theorem ordered_bump (S : J → Finset (Fin n)) (p : J → ℝ) (j : J) (r : ℝ) (hr : 0 < r)
    (G : Matrix (Fin n) (Fin n) ℝ) (hg : G.PosSemidef)
    (init : Initial (S j)) (ord : ∀ i ∈ S j, ∀ k ∈ S j, i ≤ k → load S p k ≤ load S p i)
    (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ a, bump p j r a ≤ 1)
    (hb : ∀ i, load S (bump p j r) i < 1)
    (pd : (stack (bump p j r) S G).PosDef) :
    (stack (bump p j r) S G).det / vert S (bump p j r) ≤
    (stack p S G).det / vert S p := by
  obtain ⟨W,hW,htri⟩ := triangular G hg
  subst G
  rw [← unstack] at pd
  rw [← unstack,← unstack]
  let V := fun j => W.submatrix id (fun a : S j => a.val)
  let Q := fun j => proj (V j)
  let q := bump p j r
  have hd := pd.add_posSemidef (posSemidef_conjTranspose_mul_self (pack q V))
  change (blockDiagonal' (fun a => (V a)ᴴ * V a) - _ + (pack q V)ᴴ * pack q V).PosDef at hd
  rw [sub_add_cancel] at hd
  have pos (a) : ((V a)ᴴ * V a).PosDef := by
    let f := fun x : S a => (⟨a,x⟩ : Rows S)
    have inj : Function.Injective f := by intro x y h; simpa [f] using h
    have hm := hd.submatrix inj
    apply Eq.mp _ hm
    congr 1
    ext x y
    exact blockDiagonal'_apply_eq (fun l => (V l)ᴴ * V l) a x y
  have hq := fun a => (proj_spec (V a) (pos a)).1
  have qp (a) : 0 ≤ q a := add_nonneg (hp a) (by split <;> linarith)
  have mp : (1 - mix Q q).PosDef := by
    apply (avg_psd Q hq q qp ht).posDef_iff_det_ne_zero.mpr
    have h := pd.det_pos.ne'
    rw [split_det q qp V pos] at h
    exact right_ne_zero_of_mul h
  have dom : Dominates (fun i => mix Q p i i) (load S p) := by
    simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact flag_dominates Q p hp S hq V pos (fun a => proj_maps _ (pos a)) (fun _ _ _ h => htri _ _ h)
  have eq : Q j = diagOn (S j) := proj_on (S j) (V j) (pos j) fun i hi x =>
    htri i x.val (lt_of_not_ge fun h => hi (init _ x.property i h))
  rw [split_det q qp V pos,split_det p hp V pos, mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (step_mix Q S p j r hr hq eq dom init ord hb mp)
    (prod_nonneg fun a _ => (pos a).det_pos.le)
end Ferrers
