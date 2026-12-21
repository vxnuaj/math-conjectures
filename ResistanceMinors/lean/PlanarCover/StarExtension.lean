module
public import PlanarCover.StarMarks
/-! Extend a graph on a fixed finite type by exactly the vertices
needed for the chosen decorations. Old potentials restrict without
any cost at the inactive vertices. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {k : ℕ}
variable {r : V → ℕ}

def emptyRoom (G : V → Finset V) (m : ℕ) : V ⊕ Fin m → Finset (V ⊕ Fin m)
  | .inl x => (G x).image Sum.inl
  | .inr _ => ∅

def emptyNet (sc : SimpleConnected G) (lip : ∀ x y, y ∈ G x → r x ≤ r y+1)
    (m : ℕ) : Net (V ⊕ Fin m) where
  live := univ.image Sum.inl
  G := emptyRoom G m
  level := Sum.elim r (fun _ => 0)
  simple := by rintro (x|x) <;> simp [emptyRoom,sc.1]
  sym := by rintro (x|x) (y|y) <;> simp [emptyRoom,sc.2.1]
  present := by rintro (x|x) y e <;> simp_all only [emptyRoom,notMem_empty]
                exact mem_image_of_mem _ (mem_univ _)
  lip := by
    rintro (x|x) (y|y) h <;> simp [emptyRoom] at h
    exact lip x y h
  connected := by
    intro z e i j hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    refine sc.2.2 (z ∘ Sum.inl) ?_ x y trivial trivial
    intro a b _ _ h
    exact e _ _ (mem_image_of_mem _ (mem_univ a)) (mem_image_of_mem _ (mem_univ b))
      (mem_image_of_mem _ h)

lemma empty_energy (G : V → Finset V) (m : ℕ) (f : V ⊕ Fin m → ℚ) :
    E (emptyRoom G m) f = E G (f ∘ Sum.inl) := by
  rw [E,Fintype.sum_sum_type]
  simp only [emptyRoom,sum_empty,sum_const_zero,add_zero, sum_image Sum.inl_injective.injOn]
  rfl

/-- A sufficient lower bound on conduction after multiplying the
selected edges by c(t). All graphs in the conclusion are unweighted. -/
theorem strengthen (sc : SimpleConnected G) (lip : ∀ x y, y ∈ G x → r x ≤ r y+1)
    (hk : 2 ≤ k) (size : Fintype.card V ≤ k) (t : ℕ)
    (S : Finset V) (p : V → V) (e : ∀ x ∈ S, p x ∈ G x)
    (a b : V) (lo : r a = 0) (sep : 0 < r b) (K : ℚ)
    (test : ∀ f : V → ℚ, f a = 1 → f b = 0 →
      2*K ≤ E G f + 2*(c t-1)*(∑ x ∈ S, (f x-f (p x))^2)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : W → Finset W),
      SimpleConnected H ∧ Excludes H (k+1) ∧ InFamily H k ∧
      ∃ x y, x ≠ y ∧ r b ≤ distance H x y ∧ (K:ℝ) ≤ capacity H x y := by
  let m := S.card * tips t
  let W := V ⊕ Fin m
  let i : V → W := Sum.inl
  let u : W → W := Sum.elim (i ∘ p) Sum.inr
  let d := emptyNet sc lip m
  have j : Function.Injective i := Sum.inl_injective
  have s : d.live.card = Fintype.card V :=
    (card_image_of_injective univ j).trans card_univ
  have h : ∀ z ∈ S.image i, u z ∈ d.G z := by
    intro z hz
    obtain ⟨v,w,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem i (e _ w)
  have room : d.live.card+(S.image i).card*tips t = Fintype.card W := by
    rw [s,card_image_of_injective S j,Fintype.card_sum,Fintype.card_fin]
  obtain ⟨g,f,z,o,inF,bill⟩ := plant hk t (S.image i) u (s.trans_le size) h room
  have original (v) : g.level (i v) = r v :=
    f.fix _ (mem_image_of_mem i (mem_univ v))
  have ne : i a ≠ i b := by
    intro l
    have l' := j l
    exact sep.ne (lo.symm.trans (congrArg r l'))
  have q := distant (d := g) (i b) (i a) _ (distance_mem z (i a) (i b))
  rw [original,original,lo,zero_add] at q
  refine ⟨W,_,_,g.G,z,o,inF,i a,i b,ne,q,?_⟩
  have l (v : W → ℚ) (va : v (i a) = 1) (vb : v (i b) = 0) : 2*K ≤ E g.G v := by
    apply (test (v ∘ i) va vb).trans
    have x := bill v
    rw [sum_image j.injOn] at x
    change E (emptyRoom G m) v + _ ≤ _ at x
    rw [empty_energy] at x
    exact x
  have w := lower_capacity ne l
  push_cast at w
  linarith only [w]

end Cover.Voltage.Strip
