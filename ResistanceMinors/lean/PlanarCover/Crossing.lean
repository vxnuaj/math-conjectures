module
public import PlanarCover.Loss
/-! A cut in the accessible sets forces flux across each pair of interior levels. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X K : Finset V} {f : V → ℚ} {u v : V} {r : V → ℕ}
variable {c : V → Fin 3} {m i : ℕ}

def leftOf (G : V → Finset V) (X A B : Finset V) (f : V → ℚ) (c : V → Fin 3)
    (r : V → ℕ) (i : ℕ) (u : V) :=
  u ∈ A ∨ u ∈ interior X A B ∧ Access G A f 0 c u ∧
    (Access G B (flipV f) 1 c u → r u ≤ 2*i+1)

def rect (K : Finset V) (z : V → V → ℚ) (u v : V) := if u ∈ K ∧ v ∈ K then z u v else 0

lemma rect_nn : 0 ≤ rect K (flow G f) u v := by
  unfold rect
  split
  · exact flow_nn ..
  exact le_rfl

lemma between (h : Solved G X A B f) (l : Heights G A B r (4*m))
    (idx : i ∈ range (2*m-1)) (e : 0 < flow G f u v)
    (s : leftOf G X A B f c r i u) (n : ¬leftOf G X A B f c r i v) :
    u ∈ interior X A B ∧ v ∈ interior X A B := by
  obtain ⟨ux,ub,vx,va⟩ := flow_end h e
  have p := l.lip u v (flow_pos.mp e).1
  have j := mem_range.mp idx
  have ua : u ∉ A := by
    intro ua
    have t := l.root u ua
    have vb : v ∉ B := fun a => by have := l.top _ a; omega
    exact n (.inr ⟨inside.mpr ⟨vx,va,vb⟩,.move (.base ua) (.inl ua) e,by intro; omega⟩)
  have vb : v ∉ B := by
    intro vb
    have z := l.top _ vb
    have b : Access G B (flipV f) 1 c u :=
      .move (.base vb) (.inl vb) (by rwa [flow_flip h.sym])
    have a := (s.resolve_left ua).2.2 b
    omega
  exact ⟨inside.mpr ⟨ux,ua,ub⟩,inside.mpr ⟨vx,va,vb⟩⟩

lemma edge_flux (h : Solved G X A B f) (l : Heights G A B r (4*m))
    (idx : i ∈ range (2*m-1)) (c : V → Fin 3) (u v : V) :
    (tick (leftOf G X A B f c r i u) - tick (leftOf G X A B f c r i v)) * flow G f u v ≤
      leak G X A B f 0 c u v + leak G X B A (flipV f) 1 c v u +
      rect (slice r (meeting G X A B f c) i) (flow G f) u v := by
  have a : 0 ≤ leak G X A B f 0 c u v := leak_nn
  have b : 0 ≤ leak G X B A (flipV f) 1 c v u := leak_nn
  have d : 0 ≤ rect (slice r (meeting G X A B f c) i) (flow G f) u v := rect_nn
  have w := add_nonneg (add_nonneg a b) d
  rcases (flow_nn G f u v).eq_or_lt with z|e
  · rw [← z,mul_zero]
    exact w
  by_cases s : leftOf G X A B f c r i u
  case neg =>
    rw [tick_no s]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (tick_nn _)) e.le).trans w
  rw [tick_yes s]
  by_cases n : leftOf G X A B f c r i v
  · rw [tick_yes n,sub_self,zero_mul]
    exact w
  rw [tick_no n,sub_zero,one_mul]
  obtain ⟨iu,iv⟩ := between h l idx e s n
  obtain ⟨_,red,t⟩ := s.resolve_left (inside.mp iu).2.1
  by_cases j : Access G A f 0 c v
  case neg =>
    rw [leak_eq iv red j]
    linarith only [b,d]
  have blue : Access G B (flipV f) 1 c v := by
    by_contra x
    exact n (.inr ⟨iv,j,fun q => (x q).elim⟩)
  by_cases k : Access G B (flipV f) 1 c u
  case neg =>
    have i' : u ∈ interior X B A := by simpa only [interior,union_comm] using iu
    rw [leak_eq i' blue k,flow_flip h.sym]
    linarith only [a,d]
  have p := l.lip u v (flow_pos.mp e).1
  have hu := t k
  have hv : ¬r v ≤ 2*i+1 := fun q => n (.inr ⟨iv,j,fun _ => q⟩)
  have su : u ∈ slice r (meeting G X A B f c) i :=
    mem_filter.mpr ⟨met.mpr ⟨iu,red,k⟩,by omega⟩
  have sv : v ∈ slice r (meeting G X A B f c) i :=
    mem_filter.mpr ⟨met.mpr ⟨iv,j,blue⟩,by omega⟩
  rw [rect,if_pos ⟨su,sv⟩]
  linarith only [a,b]

variable [Fintype V]

lemma paired_flux (h : Solved G X A B f) (l : Heights G A B r (4*m))
    (idx : i ∈ range (2*m-1)) (c : V → Fin 3) :
    E G f / 2 ≤ loss G X A B f 0 c + loss G X B A (flipV f) 1 c +
      ∑ u, ∑ v, rect (slice r (meeting G X A B f c) i) (flow G f) u v := by
  let z := fun u => tick (leftOf G X A B f c r i u)
  have a (u) (j : u ∈ A) : z u = 1 := tick_yes (.inl j)
  have b (u) (j : u ∈ B) : z u = 0 := by
    refine tick_no ?_
    rintro (t|⟨t,_⟩)
    · exact disjoint_left.mp h.disj t j
    exact (inside.mp t).2.2 j
  rw [flux h a b,loss,loss,sum_comm (f := fun u v => leak G X A B f 0 c v u)]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => edge_flux h l idx c u v

end Cover.Voltage.Slabs
end

