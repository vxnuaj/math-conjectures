module
public import PlanarCover.ResistanceIteration
/-! The local problems in the small-exclusion proof can have isolated
components. Bounds on rational witnesses compute the real minimum
also in that case. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Wired
open Finset Slabs Five
variable {V : Type} [DecidableEq V] {G : V → Finset V} {A B X : Finset V}

lemma local_solve (sym : Sym G) (cx : conn G X) (dis : Disjoint A B) :
    ∃ f : V → ℚ, (∀ x ∈ X, x ∈ A → f x = 1) ∧ (∀ x ∈ X, x ∈ B → f x = 0) ∧
      (∀ x ∈ X, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ x ∈ X, x ∉ A → x ∉ B → Slabs.lap (induced G X) f x = 0 := by
  by_cases n : ∃ x ∈ X, x ∈ A
  case neg =>
    exact ⟨fun _ => 0,fun x h i => (n ⟨x,h,i⟩).elim,by simp,by simp,by simp [Slabs.lap]⟩
  obtain ⟨a,i,j⟩ := n
  let S := interior X A B
  have d : Domain (induced G X) X :=
    ⟨fun x y => by simp [induced,sym x y,and_comm],conn_in cx Subset.rfl,
      fun _ _ t => (mem_filter.mp t).2.2⟩
  have miss : ∃ x ∈ X, x ∉ S := ⟨a,i,by simp [S,Slabs.inside,j]⟩
  have sub : S ⊆ X := sdiff_subset
  obtain ⟨u,z,e⟩ := d.solve sub miss (fun x => if x ∈ A then 1 else 0)
  refine ⟨u,?_,?_,?_,fun x h v w => e _ (Slabs.inside.mpr ⟨h,v,w⟩)⟩
  · intro x _ h; rw [z _ (by simp [S,Slabs.inside,h]),if_pos h]
  · intro x _ h; rw [z _ (by simp [S,Slabs.inside,h]),if_neg (disjoint_left.mp dis.symm h)]
  intro x hx
  have l := d.maximum sub miss (f := flipV u)
    (fun v hv => by rw [lap_flip,e v hv,neg_zero]) 1 (by
      intro v _ t
      unfold flipV
      rw [z _ t]
      split <;> norm_num) x hx
  exact ⟨by unfold flipV at l; linarith,d.maximum sub miss e 1 (by
    intro v _ t
    rw [z _ t]
    split <;> norm_num) x hx⟩

variable [Fintype V]

theorem solve_components (sym : Sym G) (dis : Disjoint A B) :
    ∃ f : V → ℚ, Fixed A B f ∧ Harmonic G A B (fun x => f x) := by
  choose! u l t q w using fun X (c : conn G X) => local_solve sym c dis
  let X := fun x => cell G univ x
  have cx (x) : conn G (X x) := cell_conn _ _ _
  have p (x) : x ∈ X x := cell_mem G (mem_univ x)
  let f := fun x => u (X x) x
  have a (x) (i : x ∈ A) : f x = 1 := l _ (cx x) x (p x) i
  have b (x) (i : x ∈ B) : f x = 0 := t _ (cx x) x (p x) i
  refine ⟨f,⟨a,b,fun x => q _ (cx x) x (p x)⟩,
    ⟨⟨fun x i => by simp [a x i],fun x i => by simp [b x i]⟩,?_⟩⟩
  intro x i j
  have s (y) (e : y ∈ G x) : X x = X y := cell_edge (mem_univ _) (mem_univ _) e
  have full : induced G (X x) x = G x := by
    exact filter_true_of_mem fun y e => ⟨p x,by rw [s y e];exact p y⟩
  have h : Slabs.lap G f x = 0 := by
    have y := w _ (cx x) x (p x) i j
    unfold Slabs.lap at y ⊢
    rw [full] at y
    refine Eq.trans (sum_congr rfl ?_) y
    intro z e
    change u (X x) x - u (X z) z = _
    rw [← s z e]
  unfold Slabs.lap at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum,Rat.cast_zero,Cover.lap]
    using congrArg (fun q : ℚ => (q:ℝ)) h

omit [DecidableEq V] in
theorem Harmonic.optimal {f g : V → ℝ} (h : Harmonic G A B f) (sym : Sym G)
    (t : Boundary A B g) : dir G f ≤ dir G g := by
  have z := (h.boundary_sum t).trans (h.boundary_sum h.toBoundary).symm
  have v : ∑ x, g x * Cover.lap G f x = ∑ x, f x * Cover.lap G g x := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [← pairing G sym,← pairing G sym]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have l := dir_nonneg G (g-f)
  simp only [dir_eq G sym,Pi.sub_apply,Law.lap_sub,sub_mul,mul_sub,sum_sub_distrib] at l ⊢
  linarith only [l,v,z]

end Cover.Voltage.Wired
end
