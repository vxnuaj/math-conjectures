module
public import PlanarCover.ResistanceComponents
/-! Unit currents between two sets, with one signed value per dart.
The divergence on each terminal is free subject to its total. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Wired
open Finset

variable {V : Type} [Fintype V] {G : V → Finset V}
    {A B : Finset V} {I J : V → V → ℝ} {f : V → ℝ}

def divAt (G : V → Finset V) (I : V → V → ℝ) (x : V) := ∑ y ∈ G x, I x y

def loss (G : V → Finset V) (I : V → V → ℝ) := (∑ x, ∑ y ∈ G x, (I x y)^2)/2

structure UnitFlow (G : V → Finset V) (A B : Finset V) (I : V → V → ℝ) : Prop where
  skew : ∀ x y, y ∈ G x → I x y = - I y x
  conserve : ∀ x, x ∉ A → x ∉ B → divAt G I x = 0
  source : ∑ x ∈ A, divAt G I x = 1

lemma UnitFlow.by_parts (h : UnitFlow G A B I) (sym : Five.Sym G) (g : V → ℝ) :
    ∑ x, ∑ y ∈ G x, (g x - g y) * I x y = 2 * ∑ x, g x * divAt G I x := by
  simp only [divAt, mul_sum (s := G _)]
  rw [two_mul]
  conv_rhs =>
    rhs
    rw [← reverse_sum G sym (fun x y => g x * I x y)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y i => ?_
  rw [h.skew x y i]
  ring

lemma UnitFlow.test (h : UnitFlow G A B I) (sym : Five.Sym G) (t : Boundary A B f) :
    ∑ x, ∑ y ∈ G x, (f x - f y) * I x y = 2 := by
  rw [h.by_parts sym]
  suffices ∑ x, f x * divAt G I x = 1 by rw [this,mul_one]
  rw [← sum_subset (subset_univ A) (f := fun z => f z * divAt G I z) (by
    intro z _ i
    by_cases j : z ∈ B
    · rw [t.zero _ j,zero_mul]
    rw [h.conserve _ i j,mul_zero]),← h.source]
  exact sum_congr rfl fun z i => by rw [t.one _ i,one_mul]

def normalized (G : V → Finset V) (f : V → ℝ) (x y : V) :=
  (f x-f y)/dir G f

omit [Fintype V] in
private lemma sum_div (s : Finset V) (g : V → ℝ) (r : ℝ) :
    (∑ x ∈ s, g x) / r = ∑ x ∈ s, g x / r := by simp only [div_eq_mul_inv,sum_mul]

lemma norm_div (G : V → Finset V) (f : V → ℝ) (x : V) :
    divAt G (normalized G f) x = lap G f x / dir G f := by
  simp only [divAt, normalized, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, lap]

/-- Only the component containing the terminals needs to carry current. -/
theorem Boundary.positive_on {X : Finset V} (h : Boundary A B f) (cx : conn G X)
    (a : A ⊆ X) (b : B ⊆ X) (na : A.Nonempty) (nb : B.Nonempty) :
    0 < dir G f := by
  classical
  refine (dir_nonneg G f).lt_of_ne ?_
  intro z
  obtain ⟨u,i⟩ := na
  obtain ⟨v,j⟩ := nb
  have q := cx (fun x => decide (f x = 1)) (fun x y _ _ e => by
    have l := edge_bound G f e
    rw [← z,mul_zero] at l
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (l.antisymm (sq_nonneg _)))]) u v (a i) (b j)
  simp [h.one _ i,h.zero _ j] at q

lemma Harmonic.net_symm (h : Harmonic G A B f) (sym : Five.Sym G) :
    ∑ z ∈ A, lap G f z = dir G f :=
  (h.boundary_sum h.toBoundary).symm.trans (dir_eq G sym f).symm

/-- The flow is represented on both darts of each edge. -/
lemma UnitFlow.sink (h : UnitFlow G A B I) (sym : Five.Sym G) (dis : Disjoint A B) :
    ∑ z ∈ B, divAt G I z = -1 := by
  classical
  have t := h.by_parts sym (fun _ => 1)
  simp only [sub_self,zero_mul,sum_const_zero,one_mul] at t
  rw [← sum_subset (subset_univ (A ∪ B)) (f := divAt G I) (by
    intro z _ e
    exact h.conserve z (fun i => e (mem_union_left _ i)) (fun j => e (mem_union_right _ j))),
    sum_union dis,h.source] at t
  linarith only [t]

/-- Net flux out of a cut, including cuts meeting other components. -/
theorem Harmonic.cut_flux [DecidableEq V] (h : Harmonic G A B f) (sym : Five.Sym G)
    {S : Finset V} (a : A ⊆ S) (b : Disjoint B S) :
    (∑ x ∈ S, ∑ y ∈ G x, if y ∈ S then 0 else f x - f y) = dir G f := by
  let g := fun x => if x ∈ S then (1:ℝ) else 0
  have t : Boundary A B g :=
    ⟨fun x i => if_pos (a i),fun x j => if_neg (disjoint_left.mp b j)⟩
  have q := pairing G sym g f
  rw [h.boundary_sum t,h.net_symm sym] at q
  let F := fun x y => if x ∈ S then (if y ∈ S then 0 else f x - f y) else 0
  have e (x y) : (g x - g y) * (f x - f y) = F x y + F y x := by
    unfold g F
    split_ifs <;> ring
  simp only [e,sum_add_distrib,reverse_sum G sym F] at q
  have s : ∑ x, ∑ y ∈ G x, F x y = dir G f := by linarith only [q]
  rw [← sum_subset (subset_univ S) (f := fun x => ∑ y ∈ G x, F x y)
    (by intro x _ i; simp [F,i])] at s
  exact Eq.trans (sum_congr rfl fun x i => by simp [F,i]) s

/-- For a cut with no incoming current the net flux counts just
the outward positive parts. -/
theorem Harmonic.outward [DecidableEq V] (h : Harmonic G A B f) (sym : Five.Sym G)
    {S : Finset V} (a : A ⊆ S) (b : Disjoint B S)
    (out : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S → f y ≤ f x) :
    (∑ x ∈ S, ∑ y ∈ G x, if y ∈ S then 0 else max (f x - f y) 0) = dir G f := by
  rw [← h.cut_flux sym a b]
  refine sum_congr rfl fun x i => sum_congr rfl fun y e => ?_
  split
  · rfl
  next n => exact max_eq_left (sub_nonneg.mpr (out x i y e n))

theorem Harmonic.current_of_pos (h : Harmonic G A B f) (sym : Five.Sym G)
    (p : 0 < dir G f) :
    UnitFlow G A B (normalized G f) ∧ loss G (normalized G f) = (dir G f)⁻¹ := by
  refine ⟨⟨fun x y _ => by simp [normalized,← neg_div],?_,?_⟩,?_⟩
  · intro x i j
    rw [norm_div,h.interior _ i j,zero_div]
  · simp only [norm_div,← sum_div,h.net_symm sym,div_self p.ne']
  simp only [loss,normalized,div_pow,← sum_div]
  change realE G f / dir G f ^ 2 / 2 = (dir G f)⁻¹
  have e : realE G f = 2 * dir G f := by unfold dir; ring
  rw [e]
  field_simp

theorem Harmonic.thomson_of_pos (h : Harmonic G A B f) (sym : Five.Sym G)
    (p : 0 < dir G f) (i : UnitFlow G A B I) :
    (dir G f)⁻¹ ≤ loss G I := by
  have nonneg : 0 ≤ ∑ x, ∑ y ∈ G x, ((f x-f y) - dir G f * I x y)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have exp (x y : V) : ((f x-f y) - dir G f * I x y)^2 =
      (f x-f y)^2 - (2*dir G f)*((f x-f y)*I x y) + (dir G f)^2*(I x y)^2 := by ring
  simp only [exp,sum_add_distrib,sum_sub_distrib,← mul_sum,i.test sym h.toBoundary] at nonneg
  change 0 ≤ realE G f - 2*dir G f*2 + dir G f ^ 2 * (∑ x, ∑ y ∈ G x, I x y ^ 2) at nonneg
  have e : realE G f = 2 * dir G f := by unfold dir; ring
  rw [e] at nonneg
  rw [← one_div, div_le_iff₀ p,loss]
  apply le_of_mul_le_mul_left _ p
  linarith only [nonneg]

theorem Harmonic.current (h : Harmonic G A B f) (sc : SimpleConnected G)
    (na : A.Nonempty) (nb : B.Nonempty) :
    UnitFlow G A B (normalized G f) ∧ loss G (normalized G f) = (dir G f)⁻¹ :=
  h.current_of_pos sc.2.1 (h.toBoundary.positive sc na nb)

theorem Harmonic.thomson (h : Harmonic G A B f) (sc : SimpleConnected G)
    (na : A.Nonempty) (nb : B.Nonempty) (i : UnitFlow G A B I) :
    (dir G f)⁻¹ ≤ loss G I :=
  h.thomson_of_pos sc.2.1 (h.toBoundary.positive sc na nb) i

/-- Both minima, with all competitors defined on the original graph.
The connected set X may be a proper part of that graph. -/
theorem flow_minimum [DecidableEq V] {X : Finset V} (sym : Five.Sym G)
    (cx : conn G X) (a : A ⊆ X) (b : B ⊆ X)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B) :
    ∃ f, Trial A B f ∧ Harmonic G A B f ∧ 0 < dir G f ∧
      IsLeast {r : ℝ | ∃ g, Boundary A B g ∧ dir G g = r} (dir G f) ∧
      UnitFlow G A B (normalized G f) ∧ loss G (normalized G f) = (dir G f)⁻¹ ∧
      IsLeast {r : ℝ | ∃ I, UnitFlow G A B I ∧ loss G I = r} (dir G f)⁻¹ := by
  obtain ⟨u,t,h⟩ := solve_components sym dis
  have p := h.toBoundary.positive_on cx a b na nb
  obtain ⟨i,l⟩ := h.current_of_pos sym p
  refine ⟨_,⟨h.toBoundary,fun x => ?_⟩,h,p,⟨⟨_,h.toBoundary,rfl⟩,?_⟩,i,l,
    ⟨⟨_,i,l⟩,?_⟩⟩
  · exact_mod_cast t.range x
  · rintro _ ⟨g,e,rfl⟩
    exact h.optimal sym e
  · rintro _ ⟨J,j,rfl⟩
    exact h.thomson_of_pos sym p j

end Cover.Voltage.Wired
end
