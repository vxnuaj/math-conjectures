module
public import PlanarCover.ResistanceMerge
public import PlanarCover.Partition
import Mathlib.Tactic.FieldSimp
/-! One-vertex joins of branches. The input terminals can be adjacent. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel.Merge
open Finset
variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq U] [DecidableEq W]
    {G : V → Finset V} {H : U → Finset U} {K : W → Finset W} {a b : V} {c d : U}
    {f : V → W} {g : U → W}

private lemma self_zero (sc : SimpleConnected G) (x : V) :
    distance G x x = 0 := Nat.eq_zero_of_le_zero ((Slabs.within sc).mp (center G _ _))

private lemma level_lower (s : SimpleConnected G) (x y : V) {r : V → ℕ}
    (lip : ∀ u v, v ∈ G u → r v ≤ r u+1) : r x ≤ r y + distance G x y := by
  let d : Strip.Net V :=
    ⟨univ,G,r,s.1,s.2.1,fun _ _ _ => mem_univ _,
      fun u v e => lip _ _ ((s.2.1 _ _).mp e),by simpa [conn,Joined] using s.2.2⟩
  have z := Strip.distant (d := d) x y _ (distance_mem s y x)
  rw [distance_symm s y x] at z
  exact z

variable (m : Merge G b b H c c K f g)
include m

theorem distance_series (p : SimpleConnected G) (q : SimpleConnected H) (a : V) (d : U) :
    distance K (f a) (g d) = distance G a b + distance H c d := by
  have r := m.connected p q
  apply le_antisymm
  · have j : f a ∈ ball K (f b) (distance G a b) :=
      Strip.ball_map f (fun x y e => .inr ((m.edges _ _).mpr (.inl ⟨x,y,e,rfl,rfl⟩)))
        (distance_mem p _ _)
    have w : g c ∈ ball K (g d) (distance H c d) :=
      Strip.ball_map g (fun x y e => .inr ((m.edges _ _).mpr (.inr ⟨x,y,e,rfl,rfl⟩)))
        (distance_mem q _ _)
    rw [m.start] at j
    rw [Nat.add_comm]
    exact (Slabs.within r).mp (ball_add j w)
  obtain ⟨l,u,v⟩ := m.glue (fun x => distance G x b + distance H c d)
    (fun y => distance H y d) (by simp [self_zero p]) (by simp [self_zero p])
  have L (x) : l (f x) = distance G x b + distance H c d := congrFun u x
  have R (y) : l (g y) = distance H y d := congrFun v y
  have lip (i j) (e : j ∈ K i) : l j ≤ l i + 1 := by
    rcases (m.edges i j).mp e with ⟨x,y,o,rfl,rfl⟩|⟨x,y,o,rfl,rfl⟩
    · rw [L,L]; have := Slabs.next_dist p o b; omega
    rw [R,R]; exact Slabs.next_dist q o d
  simpa only [L,R,self_zero q,zero_add] using level_lower r (f a) (g d) lip

theorem resistance_series (p : SimpleConnected G) (q : SimpleConnected H)
    (ab : a ≠ b) (cd : c ≠ d) :
    resistance K (f a) (g d) = resistance G a b + resistance H c d := by
  have r := m.connected p q
  have ne : f a ≠ g d := by
    intro e
    rcases m.meet _ _ e with h|h <;> exact ab h.1
  let A := capacity G a b
  let B := capacity H c d
  have pa : 0 < A := capacity_pos p ab
  have pb : 0 < B := capacity_pos q cd
  have pos : 0 < A+B := by positivity
  have eq : capacity K (f a) (g d) = A*B/(A+B) := by
    apply le_antisymm
    · obtain ⟨x,x1,x0,xE⟩ := real_min p ab
      obtain ⟨y,y1,y0,yE⟩ := real_min q cd
      let t := A/(A+B)
      have e : (1-t)*x b+t = t*y c+0 := by rw [x0,y1];ring
      obtain ⟨z,l,h⟩ := m.glue (fun i => (1-t)*x i+t) (fun j => t*y j+0) e e
      have u : z (f a) = 1 := (congrFun l a).trans (by simp [x1])
      have v : z (g d) = 0 := (congrFun h d).trans (by simp [y0])
      refine (cap_dir u v).trans_eq ?_
      rw [m.real_energy p (p.1 b),l,h,dir_affine,dir_affine,xE,yE]
      change (1-t)^2*A+t^2*B = _
      unfold t
      field_simp
      ring
    obtain ⟨z,i,j,h⟩ := real_min r ne
    have l := resistance_test G (z ∘ f) a b
    have u := resistance_test H (z ∘ g) c d
    simp only [Function.comp_apply,i,j,m.start,sub_zero] at l u
    rw [← h,m.real_energy p (p.1 b)]
    refine le_trans ?_ (add_le_add l u)
    change A*B/(A+B) ≤ A*(1-z (g c))^2 + B*(z (g c))^2
    rw [div_le_iff₀ pos]
    linarith only [sq_nonneg ((A+B)*z (g c)-A)]
  rw [resistance,eq]
  change (A*B/(A+B))⁻¹ = A⁻¹+B⁻¹
  field_simp
  exact add_comm ..

theorem series_exclusion {s : ℕ} (p : SimpleConnected G) (q : SimpleConnected H)
    (two : 2 ≤ s) (l : Excludes G (s+1)) (r : Excludes H (s+1)) : Excludes K (s+1) := by
  have h := m.compose p q (loop_limits (thin_of_excludes p.2.1 l) b)
    (loop_limits (thin_of_excludes q.2.1 r) c) two two
  apply excludes_of_thin (m.connected p q).2.1
  simpa only [max_self,zero_add,max_eq_left (Nat.zero_le _)] using h.original

end Cover.Voltage.Parallel.Merge
end
