import Completion.Blowup
import Repair.Leave

/-! Restrict a repair of a blow-up to one independently selected
representative from each class. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Bipartite
open Stab Dist
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B))
  (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b)

def selectorLaw (hr : ∀ a, 0 < r a) (a : A) : Stab.Dist (Fin (r a)) where
  p _ := 1 / (r a : ℝ)
  nn _ := by positivity
  total := by simp [mul_inv_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr (hr a)).ne']

abbrev Representatives (r : A → ℕ) := ∀ a, Fin (r a)

def lottery (hr : ∀ a, 0 < r a) : Stab.Dist (Representatives r) :=
  tensor (selectorLaw r hr)

theorem selected_sum (g : Clones r → ℝ) :
    (lottery r hr).avg (fun t => ∑ a, natWeights r a * g ⟨a,t a⟩) = ∑ i, g i := by
  rw [lottery,← Leave.sum_avg (tensor (selectorLaw r hr)) (fun a t => natWeights r a * g ⟨a,t a⟩),Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [reset _ a]
  simp only [update_self,Dist.const]
  simp only [avg,selectorLaw,natWeights]
  have p := Nat.cast_pos (α := ℝ) |>.mpr (hr a)
  exact sum_congr rfl (fun i _ => by field_simp)

def restrictGraph (t : Representatives r) (u : Representatives s)
    (D : Finset (Clones r × Clones s)) : Finset (A × B) :=
  univ.filter fun p => ((⟨p.1,t p.1⟩,⟨p.2,u p.2⟩) : Clones r × Clones s) ∈ D

theorem nested_restrict (t : Representatives r) (u : Representatives s)
    (D : Finset (Clones r × Clones s)) (h : NestedRows D) :
    NestedRows (restrictGraph r s t u D) := by
  intro a c
  simp only [restrictGraph,mem_filter,mem_univ,true_and]
  exact (h ⟨a,t a⟩ ⟨c,t c⟩).imp (fun l b => l ⟨b,u b⟩) (fun l b => l ⟨b,u b⟩)

theorem change_restrict (t : Representatives r) (u : Representatives s)
    (D : Finset (Clones r × Clones s)) (a : A) (b : B) :
    change E (restrictGraph r s t u D) a b =
      change (replicate r s E) D ⟨a,t a⟩ ⟨b,u b⟩ := by
  simp [change,mem_symmDiff,restrictGraph]

/-- With no restriction on multiplicities beyond positivity or on
the chosen graph D, the expected number of weighted changes is exact. -/
theorem average_changes (D : Finset (Clones r × Clones s)) :
    (lottery s hs).avg (fun u => (lottery r hr).avg (fun t =>
      rawCost (natWeights r) (natWeights s) E (restrictGraph r s t u D))) =
      ((symmDiff (replicate r s E) D).card : ℝ) := by
  rw [← rawCost_one]
  let g := change (replicate r s E) D
  have row (u : Representatives s) :
      (lottery r hr).avg (fun t =>
        rawCost (natWeights r) (natWeights s) E (restrictGraph r s t u D)) =
      ∑ b, natWeights s b * ∑ i, g i ⟨b,u b⟩ := by
    simp only [rawCost,change_restrict]
    rw [← Leave.sum_avg (lottery r hr) (fun b t => natWeights s b *
      ∑ a, natWeights r a * g ⟨a,t a⟩ ⟨b,u b⟩)]
    refine sum_congr rfl fun b _ => ?_
    rw [Dist.mul,selected_sum r hr (fun i => g i ⟨b,u b⟩)]
  simp_rw [row]
  simpa only [rawCost,one_mul] using selected_sum s hs (fun j => ∑ i, g i j)

variable [Nonempty A] [Nonempty B]

include hr hs in
theorem distance_blowup :
    distance (natWeights r) (natWeights s) E ≤ epsilon (replicate r s E) := by
  rw [← distance_one]
  obtain ⟨D,h,eq⟩ := distance_eq (fun _ => 1) (fun _ => 1) (replicate r s E)
  rw [eq,cost_one,clone_card,clone_card,← average_changes r s E hr hs D]
  have x (a) : 0 < natWeights r a := Nat.cast_pos.mpr (hr a)
  have y (b) : 0 < natWeights s b := Nat.cast_pos.mpr (hs b)
  have hxy := mul_pos (total_pos x) (total_pos y)
  rw [le_div_iff₀ hxy]
  refine le_trans ((lottery s hs).const _).symm.le ((lottery s hs).mono fun u => ?_)
  refine le_trans ((lottery r hr).const _).symm.le ((lottery r hr).mono fun t => ?_)
  exact (le_div_iff₀ hxy).mp (distance_le _ _ E _ (nested_restrict r s t u D h))

include hr hs in
theorem integral_edit :
    distance (natWeights r) (natWeights s) E ^ 3 ≤
      64 * checkDensity (natWeights r) (natWeights s) E := by
  haveI : Nonempty (Clones r) := ⟨⟨Classical.arbitrary A,⟨0,hr _⟩⟩⟩
  haveI : Nonempty (Clones s) := ⟨⟨Classical.arbitrary B,⟨0,hs _⟩⟩⟩
  rw [← fraction_blowup]
  exact (pow_le_pow_left₀ (distance_nn (fun a => Nat.cast_pos.mpr (hr a))
    (fun b => Nat.cast_pos.mpr (hs b)) E) (distance_blowup r s E hr hs) 3).trans (cubic_edit _)

end Ferrers.Bipartite
