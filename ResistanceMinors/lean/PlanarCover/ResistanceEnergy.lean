module
public import PlanarCover.ResistanceFacts
/-! Real Dirichlet principle between two wired sets.  A rational
solution to the finite system minimizes over all real competitors.
We count each edge once, including in the flow formulation. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Wired
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
  {A B : Finset V} {f g : V → ℝ}

structure Boundary (A B : Finset V) (f : V → ℝ) : Prop where
  one : ∀ x ∈ A, f x = 1
  zero : ∀ x ∈ B, f x = 0

structure Harmonic (G : V → Finset V) (A B : Finset V) (f : V → ℝ) : Prop
    extends Boundary A B f where
  interior : ∀ x, x ∉ A → x ∉ B → lap G f x = 0

/-- The exterior data are prescribed only on the two terminals.
Neither terminal has to induce a connected subgraph. -/
theorem solve (sc : SimpleConnected G) (na : A.Nonempty) (dis : Disjoint A B) :
    ∃ f : V → ℚ, Slabs.Fixed A B f ∧ Harmonic G A B (fun x => f x) := by
  let S := Slabs.interior univ A B
  have d : Slabs.Domain G univ := by
    refine ⟨sc.2.1,?_,fun _ => subset_univ _⟩
    simpa [conn,Joined] using sc.2.2
  have miss : ∃ x ∈ (univ : Finset V), x ∉ S := by
    obtain ⟨x,h⟩ := na
    exact ⟨x,mem_univ _,by simp [S,Slabs.inside,h]⟩
  have sub : S ⊆ univ := subset_univ _
  obtain ⟨u,z,e⟩ := d.solve sub miss (fun x => if x ∈ A then 1 else 0)
  have a : ∀ x ∈ A, u x = 1 := fun x i => by rw [z _ (by simp [S,Slabs.inside,i]),if_pos i]
  have b : ∀ x ∈ B, u x = 0 := fun x i => by
    rw [z _ (by simp [S,Slabs.inside,i]),if_neg (disjoint_left.mp dis.symm i)]
  refine ⟨u,⟨a,b,?_⟩,⟨⟨fun x i => by simp [a x i],fun x i => by simp [b x i]⟩,?_⟩⟩
  · intro x
    have l := d.maximum sub miss (f := Slabs.flipV u)
      (fun v hv => by rw [Slabs.lap_flip,e v hv,neg_zero]) 1 (by
        intro v _ n
        unfold Slabs.flipV
        rw [z _ n]
        split <;> norm_num) x (mem_univ _)
    refine ⟨by unfold Slabs.flipV at l; linarith,?_⟩
    exact d.maximum sub miss e 1 (by
      intro v _ n
      rw [z _ n]
      split <;> norm_num) x (mem_univ _)
  · intro x i j
    have t := e x (by simp [S,Slabs.inside,i,j])
    unfold Slabs.lap at t
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at t
    unfold lap
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum,Rat.cast_zero]
      using congrArg (fun q : ℚ => (q:ℝ)) t

omit [DecidableEq V] [Fintype V] in
lemma Boundary.distinct (h : Boundary A B f) (na : A.Nonempty) (nb : B.Nonempty) :
    ∃ a b, f a = 1 ∧ f b = 0 := by
  obtain ⟨a,i⟩ := na
  obtain ⟨b,j⟩ := nb
  exact ⟨a,b,h.one _ i,h.zero _ j⟩

omit [DecidableEq V] in
theorem Harmonic.boundary_sum (h : Harmonic G A B f) (t : Boundary A B g) :
    (∑ z, g z * lap G f z) = ∑ z ∈ A, lap G f z := by
  rw [← sum_subset (subset_univ A) (f := fun z => g z * lap G f z) (by
    intro z _ i
    by_cases j : z ∈ B
    · rw [t.zero _ j,zero_mul]
    rw [h.interior _ i j,mul_zero])]
  exact sum_congr rfl fun z i => by rw [t.one _ i,one_mul]

omit [DecidableEq V] in
lemma Harmonic.net (h : Harmonic G A B f) (sc : SimpleConnected G) :
    ∑ z ∈ A, lap G f z = dir G f :=
  (h.boundary_sum h.toBoundary).symm.trans (dir_eq G sc.2.1 f).symm

omit [DecidableEq V] in
theorem Harmonic.split (h : Harmonic G A B f) (sc : SimpleConnected G)
    (t : Boundary A B g) : dir G (g-f) = dir G g - dir G f := by
  have zero := (h.boundary_sum t).trans (h.boundary_sum h.toBoundary).symm
  simp only [dir_eq G sc.2.1,Pi.sub_apply,Law.lap_sub,sub_mul,mul_sub,sum_sub_distrib]
  linarith only [zero,Law.lap_sym sc f g]

omit [DecidableEq V] in
lemma zero_constant (sc : SimpleConnected G) (e : dir G f = 0) (x y : V) : f x = f y := by
  apply Law.propagate sc (P := fun v => f x = f v) (x := x) rfl _ y
  intro u v i z
  have q := edge_bound G f i
  rw [e,mul_zero] at q
  exact z.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp (q.antisymm (sq_nonneg _))))

omit [DecidableEq V] in
theorem Boundary.positive (h : Boundary A B f) (sc : SimpleConnected G)
    (na : A.Nonempty) (nb : B.Nonempty) : 0 < dir G f := by
  refine (dir_nonneg G _).lt_of_ne ?_
  intro t
  obtain ⟨u,v,i,j⟩ := h.distinct na nb
  have z := zero_constant sc t.symm u v
  linarith

omit [DecidableEq V] in
theorem Harmonic.minimum (h : Harmonic G A B f) (sc : SimpleConnected G)
    (na : A.Nonempty) (t : Boundary A B g) :
    dir G f ≤ dir G g ∧ (dir G f = dir G g ↔ f = g) := by
  have q := h.split sc t
  refine ⟨sub_nonneg.mp (q ▸ dir_nonneg G (g-f)),?_,by rintro rfl; rfl⟩
  intro e
  obtain ⟨a,i⟩ := na
  have z : dir G (g-f) = 0 := by rw [q,e,sub_self]
  funext v
  have eq := zero_constant sc z a v
  simp only [Pi.sub_apply,t.one a i,h.one a i] at eq
  linarith

def clip (x : ℝ) := max 0 (min 1 x)

lemma clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_drop {x y : ℝ} (h : x ≤ y) : clip y - clip x ≤ y - x := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

omit [DecidableEq V] in
lemma clip_trial (G : V → Finset V) (h : Boundary A B f) :
    Boundary A B (clip ∘ f) ∧ (∀ x, 0 ≤ clip (f x) ∧ clip (f x) ≤ 1) ∧
    dir G (clip ∘ f) ≤ dir G f := by
  refine ⟨⟨fun x i => by simp [clip,h.one x i], fun x i => by simp [clip,h.zero x i]⟩,
    fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩,?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  simp only [Function.comp_apply]
  rcases le_total (f x) (f y) with u|u
  · rw [← neg_sq,neg_sub,← neg_sq (f x-f y),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (clip_mono u)) (clip_drop u) 2
  exact pow_le_pow_left₀ (sub_nonneg.mpr (clip_mono u)) (clip_drop u) 2

end Cover.Voltage.Wired
end
