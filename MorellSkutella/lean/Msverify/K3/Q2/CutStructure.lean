/-
Two structural statements from the Q2 notes. See CutStructure.md.
Neither gives the simultaneous path selection theorem.
-/
import Msverify.K3.Q2.Dual
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Block

namespace Msverify.K3.Q2.CutStructure
open Foundation
noncomputable section

/-- Coupling coefficient +1 gives the displayed minor, -1 the two signed lower rows. -/
def pattern (z : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,1,0,0,0,0; -1,0,1,0,0,0; 0,0,0,1,1,0; 0,0,0,-1,0,-1;
     0,z,0,0,z,0; 0,0,z,0,0,z]

set_option maxHeartbeats 800000 in
theorem pattern_det (z : ℝ) : (pattern z).det = -2 * z^2 := by
  let L : Matrix (Fin 6) (Fin 6) ℝ :=
    !![1,0,0,0,0,0; -1,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0;
       0,z,z,z,z,0; 0,0,0,0,-z,z]
  let U : Matrix (Fin 6) (Fin 6) ℝ :=
    !![1,1,0,0,0,0; 0,1,0,0,1,0; 0,0,1,1,0,0; 0,0,0,-1,0,-1;
       0,0,0,0,-1,1; 0,0,0,0,0,2]
  have fac : (pattern z).submatrix id (Equiv.swap 2 4) = L * U := by
    have swap : ⇑(Equiv.swap (2 : Fin 6) 4) =
        ![⟨0,by decide⟩,⟨1,by decide⟩,⟨4,by decide⟩,⟨3,by decide⟩,⟨2,by decide⟩,⟨5,by decide⟩] := by
      funext j
      fin_cases j <;> rfl
    rw [swap]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, L, U, pattern]
    ring
  have hl : L.BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hu : U.BlockTriangular id := by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have d := congrArg Matrix.det fac
  rw [Matrix.det_permute', Equiv.Perm.sign_swap (by decide), Matrix.det_mul,
    Matrix.det_of_lowerTriangular L hl, Matrix.det_of_upperTriangular hu] at d
  norm_num [Fin.prod_univ_succ, L, U] at d
  linarith

def dagTail : Fin 4 → Fin 4 := ![0,0,0,1]
def dagHead : Fin 4 → Fin 4 := ![1,2,3,2]

theorem dag : IsRankedDAG dagTail dagHead :=
  ⟨Fin.val, by decide⟩

/-- Rows of the matrix are indexed first. The coefficients are exactly those in Dual.primal. -/
def coeff (T M : Fin 4 → Prop) : Matrix (Dual.Rows (Fin 4) (Fin 4)) (Dual.Cols (Fin 4)) ℝ :=
  Matrix.of fun i j => Dual.col dagTail dagHead T M j i

def cols : Fin 6 → Dual.Cols (Fin 4) :=
  ![.inl 0, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]

def lowerRows : Fin 6 → Dual.Rows (Fin 4) (Fin 4) :=
  ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inl 2),
    .inr (.inr (.inl 2)), .inr (.inr (.inl 3))]

def thinRows : Fin 6 → Dual.Rows (Fin 4) (Fin 4) :=
  ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inl 2),
    .inr (.inr (.inr (.inl 2))), .inr (.inr (.inr (.inl 3)))]

theorem distinct_indices : Function.Injective cols ∧ Function.Injective lowerRows ∧
    Function.Injective thinRows := by
  unfold Function.Injective
  decide

variable (T M : Fin 4 → Prop)

theorem lower_minor : (coeff T M).submatrix lowerRows cols = pattern (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact sub_zero (1 : ℝ)
    | exact zero_sub (1 : ℝ)
    | exact sub_self (0 : ℝ)

theorem thin_minor (ht : T 2) (ht' : T 3) :
    (coeff T M).submatrix thinRows cols = pattern 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact sub_zero (1 : ℝ)
    | exact zero_sub (1 : ℝ)
    | exact sub_self (0 : ℝ)
    | exact Dual.flag_of ht
    | exact Dual.flag_of ht'

theorem lower_minor_det : ((coeff T M).submatrix lowerRows cols).det = -2 := by
  rw [lower_minor, pattern_det]
  norm_num

theorem thin_minor_det (ht : T 2) (ht' : T 3) :
    ((coeff T M).submatrix thinRows cols).det = -2 := by
  rw [thin_minor T M ht ht', pattern_det]
  norm_num

theorem not_totally_unimodular : ¬(coeff T M).IsTotallyUnimodular := by
  intro h
  obtain ⟨z, hz⟩ := h 6 lowerRows cols distinct_indices.2.1 distinct_indices.1
  rw [lower_minor_det] at hz
  cases z <;> norm_num [SignType.cast] at hz

section Cuts

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  {S W : Finset V}

omit [Fintype V] [DecidableEq A] in
theorem finiteCap_closed (hs : FiniteCap X S) (hw : FiniteCap X W) :
    FiniteCap X (S ∪ W) ∧ FiniteCap X (S ∩ W) := by
  constructor <;> intro a ha <;>
    apply (show a ∈ outCut tail head S ∨ a ∈ outCut tail head W from ?_).elim (hs a) (hw a) <;>
    simp [outCut] at ha ⊢ <;> tauto

/-- Relief at a fixed vector, extended linearly from the path formula. -/
def redRelief (r : A → ℝ) (S : Finset V) : ℝ := by
  classical
  exact (∑ a ∈ inCut tail head S, if 1 ≤ X.undiscountedLower a then r a else 0) -
    ∑ a ∈ outCut tail head S, if X.Thin a then r a else 0

omit [Fintype V] in
theorem redRelief_path (P : DirectedPath tail head I.source (I.terminal 2)) (S : Finset V) :
    redRelief X (fun a => (P.flow a : ℝ)) S = (relief X P S : ℝ) := by
  classical
  simp [redRelief, relief, usableEntryCount, thinPathExitCount, thinPathExitIndicator,
    apply_ite ((↑) : ℤ → ℝ)]

def arcTerm (u v : V) (l c : ℝ) (S : Finset V) : ℝ :=
  (if u ∉ S ∧ v ∈ S then l else 0) - (if u ∈ S ∧ v ∉ S then c else 0)

omit [Fintype V] in
theorem arcTerm_supermodular (u v : V) (l c : ℝ)
    (hs : u ∈ S → v ∉ S → l ≤ c) (hw : u ∈ W → v ∉ W → l ≤ c) :
    arcTerm u v l c S + arcTerm u v l c W ≤
      arcTerm u v l c (S ∪ W) + arcTerm u v l c (S ∩ W) := by
  by_cases us : u ∈ S <;> by_cases vs : v ∈ S <;>
    by_cases uw : u ∈ W <;> by_cases vw : v ∈ W <;>
    simp [arcTerm, us, vs, uw, vw] at hs hw ⊢ <;> linarith

/-- A fat arc contributes a modular term on finite-cap sets. -/
theorem fat_modular (hs : FiniteCap X S) (hw : FiniteCap X W) (a : A)
    (hf : I.d2 ≤ X.aggregate a) (l c : ℝ) :
    arcTerm (tail a) (head a) l c S + arcTerm (tail a) (head a) l c W =
    arcTerm (tail a) (head a) l c (S ∪ W) + arcTerm (tail a) (head a) l c (S ∩ W) := by
  have noExit {D : Finset V} (hd : FiniteCap X D) (h : tail a ∈ D) (k : head a ∉ D) : False :=
    hf.not_gt ((finiteCap_iff_no_fat_exit X D).mp hd a (by simp [outCut, h, k]))
  have sm (u v : ℝ) := arcTerm_supermodular (S := S) (W := W) (tail a) (head a) u v
    (fun h k => (noExit hs h k).elim) (fun h k => (noExit hw h k).elim)
  refine le_antisymm (sm l c) ?_
  have neg (D : Finset V) :
      arcTerm (tail a) (head a) (-l) (-c) D = -arcTerm (tail a) (head a) l c D := by
    unfold arcTerm
    split_ifs <;> ring
  have h := sm (-l) (-c)
  simp only [neg] at h
  linarith

def entry (r : A → ℝ) (a : A) : ℝ :=
  (X.undiscountedLower a : ℝ) - if 1 ≤ X.undiscountedLower a then r a else 0

/-- The value on a fat arc is a placeholder. Such an arc cannot leave a finite-cap set. -/
def exitCost (r : A → ℝ) (a : A) : ℝ := by
  classical
  exact 1 - if X.Thin a then r a else 0

theorem deficit_expansion (r : A → ℝ) (hs : FiniteCap X S) :
    (baselineDeficit X S : ℝ) - redRelief X r S =
      (∑ v ∈ S, (lowerSupply tail head I v : ℝ)) +
      ∑ a, arcTerm (tail a) (head a) (entry X r a) (exitCost X r a) S := by
  classical
  have card : (thinExits X S).card + (midExits X S).card = (outCut tail head S).card := by
    rw [← Finset.card_union_of_disjoint (thinExits_disjoint_midExits X S),
      thinExits_union_midExits X S hs]
  have hc : ((thinExits X S).card : ℝ) + ((midExits X S).card : ℝ) =
      ((outCut tail head S).card : ℝ) := by exact_mod_cast card
  unfold baselineDeficit arcTerm
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change _ = _ + ((∑ a ∈ inCut tail head S, entry X r a) -
    ∑ a ∈ outCut tail head S, exitCost X r a)
  unfold redRelief
  simp only [entry, exitCost, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast]
  linarith

theorem entry_le_exitCost {r : A → ℝ} (hr : ∀ a, 0 ≤ r a ∧ r a ≤ 1)
    (a : A) (ha : X.Thin a ∨ X.Mid a) : entry X r a ≤ exitCost X r a := by
  classical
  rcases ha with ht | hm
  · have hzero := (k3_window_certificate X (X.pathDecomposition _ _)).thin_lower_zero a ht
    simp [entry, exitCost, hzero, ht, (hr a).2]
  · have ht : ¬X.Thin a := fun h => thin_not_mid X a h hm
    have hle : (X.undiscountedLower a : ℝ) ≤ 1 := by
      exact_mod_cast X.undiscountedLower_le_one_of_mid (X.pathDecomposition _ _) a hm
    simp only [entry, exitCost, if_neg ht, sub_zero]
    split <;> linarith [(hr a).1]

theorem unrelieved_supermodular {r : A → ℝ} (hr : ∀ a, 0 ≤ r a ∧ r a ≤ 1)
    (hs : FiniteCap X S) (hw : FiniteCap X W) :
    ((baselineDeficit X S : ℝ) - redRelief X r S) +
      ((baselineDeficit X W : ℝ) - redRelief X r W) ≤
    ((baselineDeficit X (S ∪ W) : ℝ) - redRelief X r (S ∪ W)) +
      ((baselineDeficit X (S ∩ W) : ℝ) - redRelief X r (S ∩ W)) := by
  obtain ⟨hu, hi⟩ := finiteCap_closed X hs hw
  rw [deficit_expansion X r hs, deficit_expansion X r hw, deficit_expansion X r hu,
    deficit_expansion X r hi, add_add_add_comm, add_add_add_comm (∑ v ∈ S ∪ W, _),
    Finset.sum_union_inter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro a _
  exact arcTerm_supermodular _ _ _ _
    (fun h k => entry_le_exitCost X hr a (hs a (by simp [outCut, h, k])))
    (fun h k => entry_le_exitCost X hr a (hw a (by simp [outCut, h, k])))

theorem baseline_supermodular (hs : FiniteCap X S) (hw : FiniteCap X W) :
    baselineDeficit X S + baselineDeficit X W ≤
      baselineDeficit X (S ∪ W) + baselineDeficit X (S ∩ W) := by
  have h := unrelieved_supermodular X (r := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) hs hw
  simp [redRelief] at h
  exact_mod_cast h

theorem flow_supermodular {r : A → ℝ}
    (hr : RealSTFlow tail head I.source (I.terminal 2) 1 r)
    (hs : FiniteCap X S) (hw : FiniteCap X W) :
    ((baselineDeficit X S : ℝ) - redRelief X r S) +
      ((baselineDeficit X W : ℝ) - redRelief X r W) ≤
    ((baselineDeficit X (S ∪ W) : ℝ) - redRelief X r (S ∪ W)) +
      ((baselineDeficit X (S ∩ W) : ℝ) - redRelief X r (S ∩ W)) :=
  unrelieved_supermodular X (fun a => ⟨hr.1 a,
    (hr.pathDecomposition tail head I.dag (I.terminal_ne_source 2) zero_le_one).flow_le_value
      tail head a⟩) hs hw

theorem path_supermodular (P : DirectedPath tail head I.source (I.terminal 2))
    (hs : FiniteCap X S) (hw : FiniteCap X W) :
    (baselineDeficit X S - relief X P S) + (baselineDeficit X W - relief X P W) ≤
      (baselineDeficit X (S ∪ W) - relief X P (S ∪ W)) +
      (baselineDeficit X (S ∩ W) - relief X P (S ∩ W)) := by
  have h := unrelieved_supermodular X (r := fun a => (P.flow a : ℝ))
    (fun a => by rcases P.flow_eq_zero_or_one a with h | h <;> simp [h]) hs hw
  simp only [redRelief_path] at h
  exact_mod_cast h

end Cuts

end
end Msverify.K3.Q2.CutStructure
