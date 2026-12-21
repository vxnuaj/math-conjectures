module
public import PlanarCover.Reduction
/-! Downhill edge currents, summation by parts and the flux across any terminal cut. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X : Finset V} {f g : V → ℚ} {x y : V}

def flow (G : V → Finset V) (f : V → ℚ) (x y : V) :=
  if y ∈ G x then max (f x - f y) 0 else 0

lemma flow_nn (G : V → Finset V) (f : V → ℚ) (x y : V) : 0 ≤ flow G f x y := by
  unfold flow
  split
  · exact le_max_right _ _
  exact le_rfl

lemma flow_pos : 0 < flow G f x y ↔ y ∈ G x ∧ f y < f x := by
  by_cases h : y ∈ G x <;> simp [flow,h]

lemma flow_flip (sym : Sym G) (f : V → ℚ) (x y : V) : flow G (flipV f) x y = flow G f y x := by
  simp only [flow,sym x y,flipV,show 1-f x-(1-f y) = f y-f x by ring]

lemma flow_diff (sym : Sym G) (f : V → ℚ) (x y : V) :
    flow G f x y - flow G f y x = if y ∈ G x then f x - f y else 0 := by
  by_cases h : y ∈ G x
  · simp only [flow,← sym x y,if_pos h]
    rcases le_total (f x) (f y) with a|a
    · rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr a)]
      ring
    rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a),sub_zero]
  simp [flow,← sym x y,h]

lemma flow_sq (G : V → Finset V) (f : V → ℚ) (x y : V) :
    (f x - f y)*flow G f x y = flow G f x y ^ 2 := by
  by_cases p : 0 < flow G f x y
  · obtain ⟨a,b⟩ := flow_pos.mp p
    rw [flow,if_pos a,max_eq_left (sub_nonneg.mpr b.le),sq]
  rw [le_antisymm (not_lt.mp p) (flow_nn ..)]
  norm_num

lemma flow_end (h : Solved G X A B f) (e : 0 < flow G f x y) :
    x ∈ X ∧ x ∉ B ∧ y ∈ X ∧ y ∉ A := by
  obtain ⟨a,b⟩ := flow_pos.mp e
  refine ⟨h.supp _ ((h.sym _ _).mp a),?_,h.supp _ a,?_⟩
  · intro j
    rw [h.zero _ j] at b
    exact b.not_ge (h.range y).1
  · intro j
    rw [h.one _ j] at b
    exact b.not_ge (h.range x).2

variable [Fintype V]

lemma divergence (sym : Sym G) (f : V → ℚ) (x : V) :
    (∑ y, flow G f x y) - (∑ y, flow G f y x) = lap G f x := by
  simp [← sum_sub_distrib,flow_diff sym,lap]

lemma balance (h : Solved G X A B f) (i : x ∈ interior X A B) :
    ∑ y, flow G f x y = ∑ y, flow G f y x :=
  sub_eq_zero.mp ((divergence h.sym f x).trans (h.harm x i))

lemma green (sym : Sym G) (f g : V → ℚ) :
    ∑ x, ∑ y, (g x-g y)*flow G f x y = ∑ x, g x * lap G f x := by
  simp only [← divergence sym f,mul_sub,mul_sum,sub_mul,sum_sub_distrib]
  congr 1
  rw [sum_comm]

lemma dissipation (sym : Sym G) (f : V → ℚ) :
    E G f / 2 = ∑ x, ∑ y, flow G f x y ^ 2 := by
  have t (x y) : (if y ∈ G x then (f x-f y)^2 else (0:ℚ)) =
      flow G f x y ^ 2 + flow G f y x ^ 2 := by
    rw [← flow_sq,← flow_sq]
    have e := congrArg ((f x-f y) * ·) (flow_diff sym f x y)
    split_ifs at * <;> linarith only [e]
  have a : E G f = ∑ x, ∑ y, if y ∈ G x then (f x-f y)^2 else (0:ℚ) := by simp [E]
  rw [a]
  simp only [t,sum_add_distrib]
  rw [sum_comm (f := fun x y => flow G f y x ^ 2)]
  ring

lemma flux (h : Solved G X A B f) (a : ∀ x ∈ A, g x = 1) (b : ∀ x ∈ B, g x = 0) :
    E G f / 2 = ∑ x, ∑ y, (g x-g y)*flow G f x y := by
  rw [green h.sym,dissipation h.sym]
  simp only [← flow_sq]
  rw [green h.sym]
  refine sum_congr rfl fun x _ => ?_
  by_cases i : x ∈ A
  · rw [a x i,h.one x i]
  by_cases j : x ∈ B
  · rw [b x j,h.zero x j]
  by_cases w : x ∈ X
  · simp [h.harm x (inside.mpr ⟨w,i,j⟩)]
  have e : G x = ∅ := eq_empty_iff_forall_notMem.mpr fun y z => w (h.supp _ ((h.sym _ _).mp z))
  simp [lap,e]

lemma has_parent (G : V → Finset V) (f : V → ℚ) (x : V) :
    ∃ u, ∀ v, flow G f v x ≤ flow G f u x := by
  obtain ⟨u,_,h⟩ := exists_max_image univ (fun v => flow G f v x) ⟨x,mem_univ _⟩
  exact ⟨u,fun v => h v (mem_univ _)⟩

def parent (G : V → Finset V) (f : V → ℚ) (x : V) := Classical.choose (has_parent G f x)

def incoming (G : V → Finset V) (f : V → ℚ) (x : V) := flow G f (parent G f x) x

lemma incoming_ge (G : V → Finset V) (f : V → ℚ) (x v : V) : flow G f v x ≤ incoming G f x :=
  Classical.choose_spec (has_parent G f x) v

lemma incoming_nn (G : V → Finset V) (f : V → ℚ) (x : V) : 0 ≤ incoming G f x := flow_nn ..

lemma incoming_le (h : Solved G X A B f) (i : x ∈ interior X A B) :
    incoming G f x ≤ ∑ y, flow G f x y := by
  rw [balance h i]
  exact single_le_sum (f := fun v => flow G f v x) (fun v _ => flow_nn ..) (mem_univ _)

end Cover.Voltage.Slabs
end

