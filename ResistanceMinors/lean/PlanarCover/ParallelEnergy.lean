module
public import PlanarCover.BranchJoin
/-! Only real edges contribute to distances and Dirichlet energy. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {G : V → Finset V} {H : U → Finset U} {K : W → Finset W} {a b : V} {c d : U}
    {f : V → W} {g : U → W} {q : ℕ}

def darts (G : V → Finset V) := univ.filter fun e : V × V => e.2 ∈ G e.1

lemma energy_sum (G : V → Finset V) (h : V → ℚ) :
    E G h = ∑ e ∈ darts G, (h e.1 - h e.2)^2 := by
  rw [darts,sum_filter,Fintype.sum_prod_type]
  unfold E
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  simp

omit [Fintype W] in
lemma image_darts (G : V → Finset V) (f : V → W) (x y : W) :
    (x,y) ∈ (darts G).image (Prod.map f f) ↔ embeddedEdge G f x y := by
  simp [darts,embeddedEdge,Prod.map,Prod.exists]

lemma far_ne (h : a ∉ ball G b q) : a ≠ b := by
  rintro rfl
  exact h (center G ..)

lemma far_no_link (h : a ∉ ball G b (q+1)) : a ∉ G b :=
  fun e => h (absorb G q (center G b q) e)

namespace Merge
variable (m : Merge G a b H c d K f g)
include m

theorem darts_sum {T : Type} [AddCommMonoid T] (p : SimpleConnected G) (h : a ∉ G b)
    (w : W → W → T) :
    ∑ e ∈ darts K, w e.1 e.2 =
      (∑ e ∈ darts G, w (f e.1) (f e.2)) + ∑ e ∈ darts H, w (g e.1) (g e.2) := by
  have eq : darts K = (darts G).image (Prod.map f f) ∪ (darts H).image (Prod.map g g) := by
    ext ⟨x,y⟩
    rw [mem_union,image_darts,image_darts,m.edges x y |>.symm]
    simp [darts]
  have dis : Disjoint ((darts G).image (Prod.map f f)) ((darts H).image (Prod.map g g)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ i j
    obtain ⟨u,v,e,hu,hv⟩ := (image_darts _ _ _ _).mp i
    obtain ⟨w,t,_,hw,ht⟩ := (image_darts _ _ _ _).mp j
    have l := m.meet u w (hu.trans hw.symm)
    have r := m.meet v t (hv.trans ht.symm)
    rcases l with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases r with ⟨eq,_⟩|⟨eq,_⟩ <;> subst v
    · exact p.1 _ e
    · exact h ((p.2.1 _ _).mp e)
    · exact h e
    · exact p.1 _ e
  rw [eq,sum_union dis,
    sum_image (m.left.prodMap m.left).injOn,sum_image (m.right.prodMap m.right).injOn]
  rfl

theorem energy_if (p : SimpleConnected G) (h : a ∉ G b) (z : W → ℚ) :
    E K z = E G (z ∘ f) + E H (z ∘ g) := by
  rw [energy_sum,energy_sum,energy_sum]
  exact m.darts_sum p h (fun u v => (z u-z v)^2)

theorem energy (p : SimpleConnected G) (h : a ∉ ball G b (q+1)) (z : W → ℚ) :
    E K z = E G (z ∘ f) + E H (z ∘ g) := m.energy_if p (far_no_link h) z

omit [Fintype W] in
lemma at_hub (h : c ∉ ball H d q) {u : V} {v : U} (e : f u = g v) (w : v ∈ ball H d q) :
    u ∈ ball G b q := by
  rcases m.meet _ _ e with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact (h w).elim
  exact center G _ q

theorem preserve (x : a ∉ ball G b q) (y : c ∉ ball H d q) :
    f a ∉ ball K (f b) q := by
  classical
  have u := monotone_nat_of_le_succ (larger G b)
  have v := monotone_nat_of_le_succ (larger H d)
  have step (i : ℕ) (lo : i ≤ q) (w) (h : w ∈ ball K (f b) i) :
      w ∈ (ball G b i).image f ∨ w ∈ (ball H d i).image g := by
    induction i generalizing w with
    | zero =>
      simp [ball] at h ⊢
      exact Or.inl h
    | succ i ih =>
      have l : i ≤ q := by omega
      rw [ball.eq_2] at h
      rcases mem_union.mp h with old|fresh
      · exact (ih l _ old).imp (fun e => image_subset_image (larger G b i) e)
          (fun e => image_subset_image (larger H d i) e)
      obtain ⟨_,p,hp,e⟩ := mem_filter.mp fresh
      have xx : a ∉ ball G b i := fun t => x (u l t)
      have yy : c ∉ ball H d i := fun t => y (v l t)
      have lft (z : V) (e : f z = p) : z ∈ ball G b i := by
        rcases ih l _ hp with j|j
        · obtain ⟨j,hj,t⟩ := mem_image.mp j
          rwa [m.left (e.trans t.symm)]
        obtain ⟨j,hj,t⟩ := mem_image.mp j
        exact m.at_hub yy (e.trans t.symm) hj
      have rgt (z : U) (e : g z = p) : z ∈ ball H d i := by
        rcases ih l _ hp with j|j <;> obtain ⟨j,hj,t⟩ := mem_image.mp j
        · exact m.rev.at_hub xx (e.trans t.symm) hj
        rwa [m.right (e.trans t.symm)]
      rcases (m.edges _ _).mp e with ⟨j,k,t,r,s⟩|⟨j,k,t,r,s⟩
      · exact Or.inl (mem_image.mpr ⟨k,absorb G _ (lft j r) t,s⟩)
      · exact Or.inr (mem_image.mpr ⟨k,absorb H _ (rgt j r) t,s⟩)
  intro h
  rcases step q le_rfl _ h with l|l <;> obtain ⟨i,hi,e⟩ := mem_image.mp l
  · exact x (m.left e ▸ hi)
  exact x (m.at_hub y e.symm hi)

end Merge

end Cover.Voltage.Parallel
end
