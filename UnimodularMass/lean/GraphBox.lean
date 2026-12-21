import BinaryFaces
import CompleteMinors
import Mathlib.Tactic.FinCases
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples

def graph : Mat 4 7 := !![-1,-1,0,1,0,0,0;
                          0,-1,-1,0,1,0,0;
                          -1,0,-1,0,0,1,0;
                          -1,-1,-1,0,0,0,1]
def graphV : Fin 4 → Vec 7 :=
  ![![0,0,0,0,0,0,0], ![1,0,0,1,0,1,1], ![0,1,0,1,1,0,1], ![0,0,1,0,1,1,1]]

theorem graphEquations (x : Param 7) :
    liftA graph *ᵥ x = liftV 0 ↔
    x 3 = x 0 + x 1 ∧ x 4 = x 1 + x 2 ∧ x 5 = x 2 + x 0 ∧ x 6 = x 0 + x 1 + x 2 := by
  have t (i : Fin 4) : (liftA graph *ᵥ x) i =
      ![-x 0 - x 1 + x 3, -x 1 - x 2 + x 4, -x 0 - x 2 + x 5, -x 0 - x 1 - x 2 + x 6] i := by
    fin_cases i <;> norm_num [mulVec,dotProduct,liftA,graph,Fin.sum_univ_succ] <;> ring_nf <;> rfl
  rw [funext t]
  constructor
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    have d := congrFun h 3
    norm_num [liftV] at a b c d
    change -x 0 - x 2 + x 5 = 0 at c
    change -x 0 - x 1 - x 2 + x 6 = 0 at d
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    funext i
    fin_cases i <;> norm_num [liftV,a,b,c,d]
    ring

theorem graphCorner (i : Fin 4) : liftV (graphV i) ∈ boxFiber graph 0 1 0 := by
  rw [liftBox]
  simp only [fiber,mem_filter,mem_Icc,Pi.le_def,funext_iff]
  fin_cases i <;> decide

theorem graphHull : boxFiber graph 0 1 0 = convexHull ℝ (liftV '' Set.range graphV) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨e,f,g,k⟩ := (graphEquations x).mp hx.2
    let w : Fin 4 → ℝ := ![1-x 6,x 0,x 1,x 2]
    have nn (i : Fin 4) (_ : i ∈ univ) : 0 ≤ w i := by
      have a := hx.1.1 0
      have b := hx.1.1 1
      have c := hx.1.1 2
      have d := hx.1.2 6
      norm_num [liftV] at a b c d
      fin_cases i <;> simp [w] <;> linarith
    have one : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_four,k]; ring
    have eq : ∑ i, w i • liftV (graphV i) = x := by
      ext j
      rw [Fin.sum_univ_four]
      fin_cases j <;> simp [w,graphV,liftV,Matrix.cons_val,e,f,g,k]
      ring
    exact eq ▸ (convex_convexHull ℝ _).sum_mem nn one (fun i _ =>
      subset_convexHull ℝ _ ⟨graphV i,Set.mem_range_self i,rfl⟩)
  · apply convexHull_min _ (boxConvex _ _ _ _)
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact graphCorner i

theorem graphIdentity : graph.submatrix id ![3,4,5,6] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem graphMinor : (graph.submatrix id ![0,1,2,6]).det = -2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three]
  decide

theorem beyond : BoxIntegral graph 0 1 0 ∧ ¬UnimodularRows graph ∧
    ¬graph.IsTotallyUnimodular := by
  have bad : (graph.submatrix id ![0,1,2,6]).det ∉ Set.range SignType.cast := by
    rw [graphMinor]
    rintro ⟨s,h⟩
    cases s <;> norm_num at h
  exact ⟨binaryBox graphHull,fun h => bad (h.all _),
    fun h => bad ((isTotallyUnimodular_iff _).mp h 4 id _)⟩

end Mass.Examples
