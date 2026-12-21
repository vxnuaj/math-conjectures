module
public import PlanarCover.ResistanceInsertion
public import PlanarCover.ResistanceEnergy
public import PlanarCover.ParallelEnergy
/-! Two-terminal series and parallel reductions at the level of actual
graph distances and real Dirichlet minima. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {G : V → Finset V} {H : U → Finset U} {K : W → Finset W} {a b : V} {c d : U}
    {f : V → W} {g : U → W}

lemma real_sum (G : V → Finset V) (h : V → ℝ) :
    realE G h = ∑ e ∈ darts G, (h e.1 - h e.2)^2 := by
  classical
  rw [darts,sum_filter,Fintype.sum_prod_type]
  unfold realE
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  simp

lemma real_min (p : SimpleConnected G) (ne : a ≠ b) :
    ∃ l : V → ℝ, l a = 1 ∧ l b = 0 ∧ dir G l = capacity G a b := by
  obtain ⟨l,w,t⟩ := Wired.solve p (singleton_nonempty a)
    (B := {b}) (by simpa using ne)
  have x := t.one _ (mem_singleton_self _)
  have y := t.zero _ (mem_singleton_self _)
  refine ⟨fun i => (l i:ℝ),x,y,(Law.minimizing p (f := fun i => (l i:ℝ)) x y ?_).symm⟩
  intro z i j
  exact t.interior _ (by simpa using i) (by simpa using j)

omit [DecidableEq V] in
lemma cap_dir {l : V → ℝ} (i : l a = 1) (j : l b = 0) : capacity G a b ≤ dir G l := by
  have bd : BddBelow (unitCosts G a b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,_,rfl⟩
    exact realE_nn _
  exact div_le_div_of_nonneg_right (csInf_le bd ⟨l,i,j,rfl⟩) (by norm_num)

omit [DecidableEq V] in
lemma dir_affine (G : V → Finset V) (l : V → ℝ) (m c : ℝ) :
    dir G (fun x => m*l x+c) = m^2 * dir G l := by
  rw [dir,dir,← mul_div_assoc]
  congr 1
  unfold realE
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma resistance_test (G : V → Finset V) (l : V → ℝ) (a b : V) :
    capacity G a b * (l a-l b)^2 ≤ dir G l := by
  by_cases z : l a-l b = 0
  · rw [z,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact dir_nonneg _ _
  let r := l a-l b
  have h := cap_dir (G := G) (a := a) (b := b)
    (l := fun x => r⁻¹*l x + -(r⁻¹*l b))
    (by rw [← sub_eq_add_neg,← mul_sub]; exact inv_mul_cancel₀ z) (by ring)
  rw [dir_affine,inv_pow,← div_eq_inv_mul] at h
  exact (le_div_iff₀ (sq_pos_of_ne_zero z)).mp h

namespace Merge
variable (m : Merge G a b H c d K f g)
include m

omit [DecidableEq V] [DecidableEq U] [Fintype W] in
lemma glue {T : Type} (v : V → T) (u : U → T) (start : v a = u c) (stop : v b = u d) :
    ∃ l : W → T, l ∘ f = v ∧ l ∘ g = u := by
  have meet (x y) (e : f x = g y) : v x = u y := by
    rcases m.meet x y e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact start
    · exact stop
  have w (i : W) : ∃ t, (∀ x, f x = i → t = v x) ∧ ∀ y, g y = i → t = u y := by
    rcases m.all i with h|h
    · obtain ⟨x,rfl⟩ := mem_ran.mp h
      exact ⟨v x,fun _ e => congrArg v (m.left e).symm,fun _ e => meet _ _ e.symm⟩
    obtain ⟨y,rfl⟩ := mem_ran.mp h
    exact ⟨u y,fun _ e => (meet _ _ e).symm,fun _ e => congrArg u (m.right e).symm⟩
  choose l i j using w
  exact ⟨l,funext fun x => i _ _ rfl,funext fun y => j _ _ rfl⟩

theorem real_energy (p : SimpleConnected G) (h : a ∉ G b) (z : W → ℝ) :
    dir K z = dir G (z ∘ f) + dir H (z ∘ g) := by
  rw [dir,dir,dir,← add_div,real_sum,real_sum,real_sum]
  exact congrArg (fun x : ℝ => x/2) (m.darts_sum p h (fun i j => (z i-z j)^2))

theorem capacity_parallel (p : SimpleConnected G) (q : SimpleConnected H)
    (ab : a ≠ b) (cd : c ≠ d) (h : a ∉ G b) :
    capacity K (f a) (f b) = capacity G a b + capacity H c d := by
  obtain ⟨x,u,v,s⟩ := real_min p ab
  obtain ⟨y,h₀,h₁,t⟩ := real_min q cd
  obtain ⟨l,hx,hy⟩ := m.glue x y (u.trans h₀.symm) (v.trans h₁.symm)
  have a1 : l (f a) = 1 := (congrFun hx _).trans u
  have b0 : l (f b) = 0 := (congrFun hx _).trans v
  apply le_antisymm
  · apply (cap_dir a1 b0).trans
    rw [m.real_energy p h,hx,hy,s,t]
  obtain ⟨z,i,j,b⟩ := real_min (m.connected p q) (m.left.ne ab)
  rw [← b,m.real_energy p h]
  exact add_le_add (cap_dir i j)
    (cap_dir (l := z ∘ g) (by simp [← m.start,i]) (by simp [← m.stop,j]))

theorem distance_parallel (p : SimpleConnected G) (q : SimpleConnected H) :
    distance K (f a) (f b) = min (distance G a b) (distance H c d) := by
  have r := m.connected p q
  apply le_antisymm
  · refine le_min ((Slabs.within r).mp ?_) ((Slabs.within r).mp ?_)
    · exact Strip.ball_map f (fun x y e => .inr ((m.edges _ _).mpr
        (.inl ⟨x,y,e,rfl,rfl⟩))) (distance_mem p a b)
    rw [m.start,m.stop]
    exact Strip.ball_map g (fun x y e => .inr ((m.edges _ _).mpr
      (.inr ⟨x,y,e,rfl,rfl⟩))) (distance_mem q c d)
  apply le_of_not_gt
  intro e
  exact m.preserve ((far_iff p).mpr (lt_min_iff.mp e).1)
    ((far_iff q).mpr (lt_min_iff.mp e).2) (distance_mem r _ _)

end Merge
end Cover.Voltage.Parallel
end
